import Paper.B2Geometry
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
namespace GramCov.SourceWeak
open Polynomial Matrix Module
open scoped BigOperators

noncomputable def rawIncrementCoefficientMap (b p q : ℕ) :
    ((Fin p → ℝ) × (Fin q → ℝ)) →ₗ[ℝ] Matrix (Fin p ⊕ Fin q) (Fin b) ℝ where
  toFun x := fun a j => Sum.elim
    (fun i => (X^(i.val+1)*Polynomial.ofFn q x.2).coeff (j.val+1))
    (fun i => (X^i.val*outputIncrement p x.1).coeff (j.val+1)) a
  map_add' x y := by
    ext a j
    cases a <;> simp [outputIncrement,mul_add]
  map_smul' c x := by
    ext a j
    cases a <;> simp [outputIncrement]

theorem raw_noise_affine_increment (b p q : ℕ) (Ah Bh : ℝ[X])
    (x : (Fin p → ℝ) × (Fin q → ℝ)) :
    rawNoiseMatrix b p q (Ah+outputIncrement p x.1) (Bh+Polynomial.ofFn q x.2)=
      rawNoiseMatrix b p q Ah Bh+rawIncrementCoefficientMap b p q x := by
  ext a j
  cases a with
  | inl i => simp [rawNoiseMatrix,rawNoisePolynomial,rawIncrementCoefficientMap,mul_add]
  | inr i =>
    have hh : Ah+outputIncrement p x.1-1=(Ah-1)+outputIncrement p x.1 := by ring
    simp [rawNoiseMatrix,rawNoisePolynomial,rawIncrementCoefficientMap,hh,mul_add]

noncomputable def projectedIncrementCoefficientMap (b p q m : ℕ)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) :
    ((Fin p → ℝ) × (Fin q → ℝ)) →ₗ[ℝ] Matrix (Fin b) (Fin m) ℝ where
  toFun x := ((strongDirectionMatrix p q m S)ᵀ*rawIncrementCoefficientMap b p q x)ᵀ
  map_add' x y := by rw [map_add,Matrix.mul_add,Matrix.transpose_add]
  map_smul' c x := by rw [map_smul,Matrix.mul_smul,Matrix.transpose_smul]; rfl

noncomputable def strongIncrementOperator (b p q m : ℕ)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) :
    ((Fin p → ℝ) × (Fin q → ℝ)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin b)) :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp
    (Matrix.toEuclideanLin.toLinearMap.comp (projectedIncrementCoefficientMap b p q m S))

noncomputable def physicalCoordinateMap (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) :
    EuclideanSpace ℝ (Fin m ⊕ Fin (k+1)) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)) :=
  (splitCoefficientMap p q m k Ac Bc S).comp
    ((LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin (k+1)) ℝ ℝ).toLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (Fin m ⊕ Fin (k+1) → ℝ)).toLinearMap)

theorem physical_coordinate_signed (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (η : EuclideanSpace ℝ (Fin m ⊕ Fin (k+1))) :
    signedParameterEquiv p q (physicalCoordinateMap p q m k Ac Bc S η)=
      fullCoordinateMap p q m k Ac Bc S (WithLp.ofLp η) := by
  rfl

/-- Quantitative open-neighborhood estimate for an actual affine operator family. -/
theorem affine_operator_uniform_gain {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E →L[ℝ] F) (L : G →L[ℝ] (E →L[ℝ] F)) (c : ℝ) (hc : 0<c)
    (hA : ∀ x : E,c*‖x‖≤‖A x‖) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ e : G,‖e‖≤δ → ∀ x : E,
      (c/2)*‖x‖≤‖(A+L e) x‖ ∧ ‖(A+L e) x‖≤C*‖x‖ := by
  let δ := c/(2*(‖L‖+1))
  have hden : 0<2*(‖L‖+1) := by positivity
  have hδ : 0<δ := div_pos hc hden
  have heq : δ*(‖L‖+1)=c/2 := by dsimp [δ]; field_simp
  have hop : ‖L‖*δ≤c/2 := by nlinarith [norm_nonneg L]
  refine ⟨δ,‖A‖+c/2+1,hδ,by positivity,?_⟩
  intro e he x
  have hLe : ‖L e‖≤c/2 := (L.le_opNorm e).trans
    ((mul_le_mul_of_nonneg_left he (norm_nonneg L)).trans hop)
  have herr : ‖(L e) x‖≤(c/2)*‖x‖ := ((L e).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hLe (norm_nonneg x))
  have htri : ‖A x‖≤‖(A+L e) x‖+‖(L e) x‖ := by
    have hh := norm_sub_le ((A+L e) x) ((L e) x)
    simpa only [ContinuousLinearMap.add_apply,add_sub_cancel_right] using hh
  constructor
  · have hl := hA x
    nlinarith
  · have ht := norm_add_le (A x) ((L e) x)
    have hbound := A.le_opNorm x
    change ‖A x+(L e) x‖≤_
    nlinarith [norm_nonneg x]


noncomputable def trueStrongOperator (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m+k)) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (((strongDirectionMatrix p q m S)ᵀ*rawNoiseMatrix (m+k) p q (1+D*Ac) (D*Bc))ᵀ))

noncomputable def coordinateStrongIncrementOperator (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) :
    EuclideanSpace ℝ (Fin m ⊕ Fin (k+1)) →L[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m+k))) :=
  LinearMap.toContinuousLinearMap ((strongIncrementOperator (m+k) p q m S).comp
    (physicalCoordinateMap p q m k Ac Bc S))

theorem actual_strong_operator_affine (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (η : EuclideanSpace ℝ (Fin m ⊕ Fin (k+1))) :
    let x := physicalCoordinateMap p q m k Ac Bc S η
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (((strongDirectionMatrix p q m S)ᵀ*rawNoiseMatrix (m+k) p q
        ((1+D*Ac)+outputIncrement p x.1) (D*Bc+Polynomial.ofFn q x.2))ᵀ))=
      trueStrongOperator p q m k D Ac Bc S+coordinateStrongIncrementOperator p q m k Ac Bc S η := by
  dsimp only
  change LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (((strongDirectionMatrix p q m S)ᵀ*rawNoiseMatrix (m+k) p q
        ((1+D*Ac)+outputIncrement p (physicalCoordinateMap p q m k Ac Bc S η).1)
        (D*Bc+Polynomial.ofFn q (physicalCoordinateMap p q m k Ac Bc S η).2))ᵀ))=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (((strongDirectionMatrix p q m S)ᵀ*rawNoiseMatrix (m+k) p q (1+D*Ac) (D*Bc))ᵀ))+
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (((strongDirectionMatrix p q m S)ᵀ*rawIncrementCoefficientMap (m+k) p q
        (physicalCoordinateMap p q m k Ac Bc S η))ᵀ))
  rw [raw_noise_affine_increment,Matrix.mul_add,Matrix.transpose_add,map_add,map_add]

/-- Uniform source Qss bounds on a genuine Euclidean ball in the complete coordinate error. -/
theorem actual_strong_covariance_neighborhood (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id) :
    ∃ δ c C : ℝ,0<δ ∧ 0<c ∧ 0<C ∧
      ∀ η : EuclideanSpace ℝ (Fin m ⊕ Fin (k+1)),‖η‖≤δ →
        let x := physicalCoordinateMap p q m k Ac Bc S η
        let Cs := (strongDirectionMatrix p q m S)ᵀ*chronologicalMatrix
          (rawNoiseMatrix (m+k) p q ((1+D*Ac)+outputIncrement p x.1)
            (D*Bc+Polynomial.ofFn q x.2))
        let Qs := Cs*Csᵀ
        (Qs-c•(1:Matrix (Fin m) (Fin m) ℝ)).PosSemidef ∧
        (C•(1:Matrix (Fin m) (Fin m) ℝ)-Qs).PosSemidef := by
  obtain ⟨c₀,C₀,hc₀,hC₀,hgain⟩ := true_strong_covariance_energy_gain p q m k D Ac Bc
    hD hDdeg hAc hA hB hsize S hS
  let A := trueStrongOperator p q m k D Ac Bc S
  let L := coordinateStrongIncrementOperator p q m k Ac Bc S
  have hAlow : ∀ β : EuclideanSpace ℝ (Fin m),Real.sqrt c₀*‖β‖≤‖A β‖ := by
    intro β
    have hh := (hgain β).1
    rw [actual_matrix_gram_energy] at hh
    change c₀*‖β‖^2≤‖A β‖^2 at hh
    have hs : (Real.sqrt c₀*‖β‖)^2≤‖A β‖^2 := by
      rw [mul_pow,Real.sq_sqrt hc₀.le]
      exact hh
    have hn : 0≤Real.sqrt c₀*‖β‖ := by positivity
    have hA0 := norm_nonneg (A β)
    nlinarith
  obtain ⟨δ,C,hδ,hC,hAff⟩ := affine_operator_uniform_gain A L (Real.sqrt c₀)
    (Real.sqrt_pos.mpr hc₀) hAlow
  refine ⟨δ,(Real.sqrt c₀/2)^2,C^2,hδ,by positivity,pow_pos hC 2,?_⟩
  intro η hη
  dsimp only
  rw [chronological_projected_gram]
  apply covariance_sandwich_of_quadratic_bounds
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose
        ((strongDirectionMatrix p q m S)ᵀ*rawNoiseMatrix (m+k) p q
          ((1+D*Ac)+outputIncrement p (physicalCoordinateMap p q m k Ac Bc S η).1)
          (D*Bc+Polynomial.ofFn q (physicalCoordinateMap p q m k Ac Bc S η).2))
  · positivity
  · positivity
  · intro β
    rw [actual_matrix_gram_energy]
    change (Real.sqrt c₀/2)^2*‖β‖^2≤
      ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (((strongDirectionMatrix p q m S)ᵀ*rawNoiseMatrix (m+k) p q
          ((1+D*Ac)+outputIncrement p (physicalCoordinateMap p q m k Ac Bc S η).1)
          (D*Bc+Polynomial.ofFn q (physicalCoordinateMap p q m k Ac Bc S η).2))ᵀ))) β‖^2 ∧
      ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (((strongDirectionMatrix p q m S)ᵀ*rawNoiseMatrix (m+k) p q
          ((1+D*Ac)+outputIncrement p (physicalCoordinateMap p q m k Ac Bc S η).1)
          (D*Bc+Polynomial.ofFn q (physicalCoordinateMap p q m k Ac Bc S η).2))ᵀ))) β‖^2≤C^2*‖β‖^2
    rw [actual_strong_operator_affine]
    have hh := hAff η hη β
    constructor
    · simpa only [← pow_two,mul_pow] using mul_self_le_mul_self (by positivity : 0≤(Real.sqrt c₀/2)*‖β‖) hh.1
    · simpa only [← pow_two,mul_pow] using mul_self_le_mul_self (norm_nonneg _) hh.2


/-- All coordinate and coercivity inputs are constructed from the actual source plant/gcd. -/
theorem source_canonical_strong_covariance_neighborhood (p q m k : ℕ) (A B D Ac Bc : ℝ[X])
    (hA0 : A.coeff 0=1) (hB0 : B.coeff 0≠0) (hD0 : D.coeff 0=1)
    (hFA : A-1=D*Ac) (hFB : B=D*Bc) (hk : D.natDegree=k)
    (hDgcd : Associated D (gcd (A-1) B))
    (hdegA : (A-1).natDegree≤p) (hdegB : B.natDegree<q)
    (htight : (A-1≠0 ∧ (A-1).natDegree=p) ∨ B.natDegree+1=q)
    (hsize : m+k+1=p+q) :
    ∃ S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)),
      Function.Bijective (fullCoordinateMap p q m k Ac Bc S) ∧
      ∃ δ c C : ℝ,0<δ ∧ 0<c ∧ 0<C ∧
        ∀ η : EuclideanSpace ℝ (Fin m ⊕ Fin (k+1)),‖η‖≤δ →
          let x := physicalCoordinateMap p q m k Ac Bc S η
          let Cs := (strongDirectionMatrix p q m S)ᵀ*chronologicalMatrix
            (rawNoiseMatrix (p+q-1) p q (A+outputIncrement p x.1)
              (B+Polynomial.ofFn q x.2))
          let Qs := Cs*Csᵀ
          (Qs-c•(1:Matrix (Fin m) (Fin m) ℝ)).PosSemidef ∧
          (C•(1:Matrix (Fin m) (Fin m) ℝ)-Qs).PosSemidef := by
  obtain ⟨hAc,hBc,hA,hB,hT⟩ := source_factor_conditions p q k A B D Ac Bc
    hA0 hB0 hD0 hFA hFB hk hdegA hdegB htight
  have hD : D≠0 := by intro he; simp [he] at hD0
  have hcop : IsCoprime Ac Bc := reduced_factors_coprime D Ac Bc hD (by simpa [← hFA,← hFB] using hDgcd)
  obtain ⟨S,hS,_,_⟩ := exists_canonical_strong_weak_coordinates p q m k Ac Bc
    hcop hAc hBc hA hB hT hsize
  refine ⟨S,full_coordinate_bijective p q m k Ac Bc hcop hAc hBc hA hB hT hsize S hS,?_⟩
  have hAA : A=1+D*Ac := by
    have hh := sub_eq_iff_eq_add.mp hFA
    simpa only [add_comm] using hh
  have hb : m+k=p+q-1 := by omega
  rw [← hb]
  simpa only [← hAA,← hFB] using actual_strong_covariance_neighborhood p q m k D Ac Bc
    hD hk.le hAc hA hB hsize S hS

end GramCov.SourceWeak
