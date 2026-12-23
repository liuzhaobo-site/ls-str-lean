import Paper.CanonicalNoise
import Mathlib.LinearAlgebra.Matrix.SchurComplement

set_option autoImplicit false
namespace GramCov.SourceWeak
open Polynomial Matrix RLS Paper002.Moment
open scoped BigOperators

noncomputable def strongWhiteningBlock (m w : ℕ) (W : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin w) (Fin m ⊕ Fin w) ℝ :=
  Matrix.fromBlocks Wᵀ 0 0 1

/-- Only the strong coordinates change when the actual stable covariance is whitened. -/
theorem strong_whitening_block_isUnit (m w : ℕ) (W : Matrix (Fin m) (Fin m) ℝ) (hW : IsUnit W) :
    IsUnit (strongWhiteningBlock m w W) := by
  have hWt : IsUnit Wᵀ := by simpa only [Matrix.isUnit_transpose] using hW
  exact Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hWt,isUnit_one⟩

theorem strong_whitening_block_mulVec (m w : ℕ) (W : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m ⊕ Fin w → ℝ) :
    strongWhiteningBlock m w W *ᵥx=Sum.elim (Wᵀ*ᵥ(x ∘Sum.inl)) (x ∘Sum.inr) := by
  simp [strongWhiteningBlock,Matrix.fromBlocks_mulVec]

/-- The full physical parameter map stays bijective, including zero-dimensional blocks. -/
theorem whitened_coordinate_bijective (m w : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E]
    (T : (Fin m ⊕ Fin w → ℝ) →ₗ[ℝ] E) (hT : Function.Bijective T)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : IsUnit W) :
    Function.Bijective (T.comp (Matrix.toLin' (strongWhiteningBlock m w W))) := by
  have hu := strong_whitening_block_isUnit m w W hW
  exact hT.comp ⟨Matrix.mulVec_injective_of_isUnit hu,Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩

/-- The actual complete Gamma projection changes by W on its strong rows and leaves the weak rows untouched. -/
theorem whitened_gamma_projection {ι : Type*} [Fintype ι] (m w : ℕ)
    (Γ : Matrix ι (Fin m ⊕ Fin w) ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (φ : ι → ℝ) :
    (Γ*strongWhiteningBlock m w W)ᵀ*ᵥφ=
      Sum.elim (W*ᵥ((Γᵀ*ᵥφ) ∘Sum.inl)) ((Γᵀ*ᵥφ) ∘Sum.inr) := by
  rw [Matrix.transpose_mul]
  simp only [strongWhiteningBlock,Matrix.fromBlocks_transpose,Matrix.transpose_transpose,
    Matrix.transpose_zero,Matrix.transpose_one]
  rw [←Matrix.mulVec_mulVec,Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec,Matrix.one_mulVec,add_zero,zero_add]

/-- The concrete source weak columns (-Ac G,Bc G) survive the actual whitening exactly. -/
theorem whitened_gamma_weak_columns {ι : Type*} [Fintype ι] (m w : ℕ)
    (Γ : Matrix ι (Fin m ⊕ Fin w) ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (a : ι) (j : Fin w) :
    (Γ*strongWhiteningBlock m w W) a (Sum.inr j)=Γ a (Sum.inr j) := by
  simp [strongWhiteningBlock,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.fromBlocks,Matrix.one_apply]

/-- The actual strong numerator has the explicitly transformed finite polynomial coefficients. -/
theorem whitened_strong_numerator (p q m k : ℕ) (Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (W : Matrix (Fin m) (Fin m) ℝ) (β : Fin m → ℝ) :
    Bc*outputIncrement p (S (Wᵀ*ᵥβ)).1-Ac*Polynomial.ofFn q (S (Wᵀ*ᵥβ)).2=
      X*Polynomial.ofFn m (Wᵀ*ᵥβ) := by
  exact canonical_strong_numerator p q m k Ac Bc hAc hA hB hsize S hS (Wᵀ*ᵥβ)

/-- The original source polynomial orders and minimum phase condition construct one complete, invertible Gamma and one actual finite stable white noise state; neither the state nor its reachability/covariance is an additional premise. -/
theorem exists_actual_whitened_source_coordinates (p q r k : ℕ) (Ac Bc : ℝ[X])
    (hp : 1≤p) (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q)
    (hsize : (r+1)+k+1=p+q)
    (hmin : ∀ z : ℂ,‖z‖≤1 → (Bc.map Complex.ofRealHom).eval z≠0)
    (v : ℝ) (hv : 0<v) :
    ∃ S : (Fin (r+1) → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)),
    ∃ W : Matrix (Fin (r+1)) (Fin (r+1)) ℝ,
    ∃ Γ : (Fin (r+1) ⊕ Fin (k+1) → ℝ) ≃ₗ[ℝ] (Fin p ⊕ Fin q → ℝ),
      IsUnit W ∧
      Γ.toLinearMap=(fullCoordinateMap p q (r+1) k Ac Bc S).comp
        (Matrix.toLin' (strongWhiteningBlock (r+1) (k+1) W)) ∧
      (∀ a i,LinearMap.toMatrix' Γ.toLinearMap a (Sum.inr i)=weakDirectionMatrix p q k Ac Bc a i) ∧
      (∀ β : Fin (r+1) → ℝ,
        Bc*outputIncrement p (S (Wᵀ*ᵥβ)).1-Ac*Polynomial.ofFn q (S (Wᵀ*ᵥβ)).2=
          X*Polynomial.ofFn (r+1) (Wᵀ*ᵥβ)) ∧
      let b:=Polynomial.toFn (r+1) Bc
      let F:=CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix b)
      let c:=(-W) *ᵥCanonicalNoise.inputImpulse b
      (∀ x : RLS.Vec (r+1),(∀ a<r+1,x ⬝ᵥ(F^a *ᵥc)=0) → x=0) ∧
      (∀ i,Summable (fun n=>|(F^n *ᵥc) i|)) ∧
      v • CanonicalNoise.impulseCovariance (fun n=>F^n *ᵥc)=1 ∧
      Filter.Tendsto (fun n=>v • (∑a∈Finset.range n,vecMulVec (F^a *ᵥc) (F^a *ᵥc)))
        Filter.atTop (nhds (1:RLS.Mat (r+1))) ∧
      ∀ (Ω : Type*) (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω),
        linearNoiseRun F c w (n+1) ω= -(W *ᵥfirKnownRegressor Bc (fun i=>w i ω) (r+1) n) := by
  obtain ⟨S,hS,hbij,hnum⟩ := exists_canonical_strong_weak_coordinates p q (r+1) k Ac Bc
    hcop hAc hBc hA hB htight hsize
  have hdegree : Bc.natDegree<r+1 := by omega
  obtain ⟨W,hW,hstate⟩ := CanonicalNoise.polynomial_companion_realization Bc hdegree hmin v hv
  let L := (fullCoordinateMap p q (r+1) k Ac Bc S).comp
    (Matrix.toLin' (strongWhiteningBlock (r+1) (k+1) W))
  let Γ := LinearEquiv.ofBijective L (whitened_coordinate_bijective (r+1) (k+1) _ _
    (full_coordinate_bijective p q (r+1) k Ac Bc hcop hAc hBc hA hB htight hsize S hS) W hW)
  refine ⟨S,W,Γ,hW,rfl,?_,?_,hstate⟩
  · intro a i
    change LinearMap.toMatrix' L a (Sum.inr i)=_
    dsimp only [L]
    rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',whitened_gamma_weak_columns]
    exact full_coordinate_weak_columns p q (r+1) k Ac Bc S a i
  · intro β
    exact hnum (Wᵀ*ᵥβ)

/-- The concrete new numerator beta ↦ X ofFn(W^T beta) is injective, including the zero-dimensional strong space. -/
theorem whitened_numerator_injective (m : ℕ) (W : Matrix (Fin m) (Fin m) ℝ) (hW : IsUnit W) :
    Function.Injective (fun β : Fin m → ℝ => (X:ℝ[X])*Polynomial.ofFn m (Wᵀ*ᵥβ)) := by
  intro β γ he
  have hp := mul_left_cancel₀ (Polynomial.X_ne_zero : (X:ℝ[X])≠0) he
  have hv := Polynomial.injective_ofFn m hp
  have hWt : IsUnit Wᵀ := by simpa only [Matrix.isUnit_transpose] using hW
  exact Matrix.mulVec_injective_of_isUnit hWt hv

/-- The true finite strong Gram stays positive definite in the same actual white coordinates. -/
theorem true_whitened_strong_covariance_positive (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : IsUnit W) :
    let Cs := (strongDirectionMatrix p q m S)ᵀ*
      chronologicalMatrix (rawNoiseMatrix (m+k) p q (1+D*Ac) (D*Bc))
    ((W*Cs)*(W*Cs)ᵀ).PosDef := by
  dsimp only
  have hQ := true_strong_covariance_positive p q m k D Ac Bc hD hDdeg hAc hA hB hsize S hS
  have hWt : IsUnit Wᵀ := by simpa only [Matrix.isUnit_transpose] using hW
  have hh := hQ.conjTranspose_mul_mul_same (B:=Wᵀ) (Matrix.mulVec_injective_of_isUnit hWt)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose,
    Matrix.transpose_mul,Matrix.mul_assoc] using hh

end GramCov.SourceWeak
