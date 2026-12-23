import Paper.SourceResidualCovariance
import Paper.B2Neighborhood

set_option autoImplicit false
set_option maxHeartbeats 8500000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators

/-- The true strong gain uses the same fixed whitening W as the actual source Gamma. -/
theorem source_whitened_strong_energy_gain (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) :
    ∃c C : ℝ,0<c ∧ 0<C ∧ ∀β : EuclideanSpace ℝ (Fin m),
      let Cs:=W*(strongDirectionMatrix p q m S)ᵀ*rawNoiseMatrix (p+q-1) p q (1+D*Ac) (D*Bc)
      c*‖β‖^2≤WithLp.ofLp β ⬝ᵥ((Cs*Csᵀ)*ᵥWithLp.ofLp β) ∧
      WithLp.ofLp β ⬝ᵥ((Cs*Csᵀ)*ᵥWithLp.ofLp β)≤C*‖β‖^2 := by
  let N : EuclideanSpace ℝ (Fin m)→ₗ[ℝ] EuclideanSpace ℝ (Fin m):=Matrix.toEuclideanLin Wᵀ
  have hN : Function.Injective N:=by
    intro x y hxy
    have hh:=congrArg WithLp.ofLp hxy
    change Wᵀ*ᵥWithLp.ofLp x=Wᵀ*ᵥWithLp.ofLp y at hh
    apply WithLp.ofLp_injective
    exact Matrix.mulVec_injective_of_isUnit (by simpa only [Matrix.isUnit_transpose] using hW) hh
  let dv:=coefficientVector (k+1) D
  have hdv : finitePolynomial dv=D:=source_filter_coefficient_vector k D hDdeg
  have hv : dv≠0:=by intro hh;apply hD;rw [←hdv,hh];simp [finitePolynomial]
  obtain ⟨c,C,hc,hC,hgain⟩:=short_nonconstant_residual_gain N hN dv hv
  refine ⟨c,C,hc,hC,?_⟩
  intro β
  dsimp only
  rw [actual_matrix_gram_energy]
  have he : (W*(strongDirectionMatrix p q m S)ᵀ*rawNoiseMatrix (p+q-1) p q (1+D*Ac) (D*Bc))ᵀ*ᵥWithLp.ofLp β=
      ((strongDirectionMatrix p q m S)ᵀ*rawNoiseMatrix (p+q-1) p q (1+D*Ac) (D*Bc))ᵀ*ᵥ(Wᵀ*ᵥWithLp.ofLp β):=by
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,←Matrix.mulVec_mulVec]
  have ht:=strong_matrix_transpose_apply (p+q-1) p q m k D Ac Bc hAc hA hB hsize S hS (N β)
  change WithLp.toLp 2 (((strongDirectionMatrix p q m S)ᵀ*rawNoiseMatrix (p+q-1) p q (1+D*Ac) (D*Bc))ᵀ*ᵥ(Wᵀ*ᵥWithLp.ofLp β))=_ at ht
  rw [he,ht,neg_mul,nonconstant_coefficient_neg_norm]
  have hh:=hgain β
  rw [hdv] at hh
  have hi : m+k=p+q-1:=by omega
  rw [hi] at hh
  exact hh

/-- The actual varying strong block stays coercive on one source neighborhood. -/
theorem source_actual_strong_covariance_neighborhood (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) :
    ∃δ c C : ℝ,0<δ ∧ 0<c ∧ 0<C ∧
      ∀e : EuclideanSpace ℝ (Fin (m+(k+1))),‖e‖≤δ→
      let x:=sourceFiniteParameterMap p q m k Ac Bc S W (WithLp.ofLp e)
      let Cs:=W*(strongDirectionMatrix p q m S)ᵀ*chronologicalMatrix
        (rawNoiseMatrix (p+q-1) p q (1+D*Ac+outputIncrement p x.1) (D*Bc+Polynomial.ofFn q x.2))
      ∀β : EuclideanSpace ℝ (Fin m),
        c*‖β‖^2≤WithLp.ofLp β ⬝ᵥ((Cs*Csᵀ)*ᵥWithLp.ofLp β) ∧
        WithLp.ofLp β ⬝ᵥ((Cs*Csᵀ)*ᵥWithLp.ofLp β)≤C*‖β‖^2 := by
  let U : EuclideanSpace ℝ (Fin (m+(k+1)))→ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ)):=
    (sourceFiniteParameterMap p q m k Ac Bc S W).comp
      (WithLp.linearEquiv 2 ℝ (Fin (m+(k+1))→ℝ)).toLinearMap
  let V : EuclideanSpace ℝ (Fin (m+(k+1)))→ₗ[ℝ] Matrix (Fin (p+q-1)) (Fin m) ℝ:={
    toFun:=fun e=>(W*(strongDirectionMatrix p q m S)ᵀ*rawIncrementCoefficientMap (p+q-1) p q (U e))ᵀ
    map_add':=by intro x y;rw [map_add,map_add,Matrix.mul_add,Matrix.transpose_add]
    map_smul':=by intro c x;rw [map_smul,map_smul,Matrix.mul_smul,Matrix.transpose_smul];rfl }
  let A:=euclideanOperator ((W*(strongDirectionMatrix p q m S)ᵀ*
    rawNoiseMatrix (p+q-1) p q (1+D*Ac) (D*Bc))ᵀ)
  let L : EuclideanSpace ℝ (Fin (m+(k+1)))→L[ℝ]
      (EuclideanSpace ℝ (Fin m)→L[ℝ] EuclideanSpace ℝ (Fin (p+q-1))):=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.toEuclideanLin.toLinearMap.comp V))
  obtain ⟨c0,C0,hc0,hC0,hgain⟩:=source_whitened_strong_energy_gain p q m k D Ac Bc hD hDdeg hAc hA hB hsize S hS W hW
  have hAlow (β : EuclideanSpace ℝ (Fin m)) : Real.sqrt c0*‖β‖≤‖A β‖:=by
    have hh:=(hgain β).1
    rw [actual_matrix_gram_energy] at hh
    change c0*‖β‖^2≤‖A β‖^2 at hh
    have hs : (Real.sqrt c0*‖β‖)^2≤‖A β‖^2:=by rw [mul_pow,Real.sq_sqrt hc0.le];exact hh
    nlinarith [norm_nonneg (A β),mul_nonneg (Real.sqrt_nonneg c0) (norm_nonneg β)]
  obtain ⟨δ,C,hδ,hC,hAff⟩:=affine_operator_uniform_gain A L (Real.sqrt c0) (Real.sqrt_pos.mpr hc0) hAlow
  refine ⟨δ,(Real.sqrt c0/2)^2,C^2,hδ,by positivity,pow_pos hC 2,?_⟩
  intro e he
  dsimp only
  intro β
  rw [chronological_projected_gram,actual_matrix_gram_energy]
  have hop : euclideanOperator ((W*(strongDirectionMatrix p q m S)ᵀ*
      rawNoiseMatrix (p+q-1) p q (1+D*Ac+outputIncrement p (U e).1)
        (D*Bc+Polynomial.ofFn q (U e).2))ᵀ)=A+L e:=by
    rw [raw_noise_affine_increment,Matrix.mul_add,Matrix.transpose_add,euclidean_operator_add]
    rfl
  change (Real.sqrt c0/2)^2*‖β‖^2≤‖euclideanOperator ((W*(strongDirectionMatrix p q m S)ᵀ*
      rawNoiseMatrix (p+q-1) p q (1+D*Ac+outputIncrement p (U e).1)
        (D*Bc+Polynomial.ofFn q (U e).2))ᵀ) β‖^2 ∧
      ‖euclideanOperator ((W*(strongDirectionMatrix p q m S)ᵀ*
      rawNoiseMatrix (p+q-1) p q (1+D*Ac+outputIncrement p (U e).1)
        (D*Bc+Polynomial.ofFn q (U e).2))ᵀ) β‖^2≤C^2*‖β‖^2
  rw [hop]
  have hh:=hAff e he β
  constructor
  · simpa only [mul_pow] using pow_le_pow_left₀ (by positivity : 0≤(Real.sqrt c0/2)*‖β‖) hh.1 2
  · simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hh.2 2

/-- The actual varying weak block uses the original fixed S and W, rather than choosing new coordinates. -/
theorem source_actual_weak_covariance_gain (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) :
    ∃c C : ℝ,0<c ∧ 0<C ∧ ∀e : Vec (m+(k+1)),
      let x:=sourceFiniteParameterMap p q m k Ac Bc S W e
      let β:=WithLp.toLp 2 (fun i : Fin m=>e (Fin.castAdd (k+1) i))
      let Cw:=(weakDirectionMatrix p q k Ac Bc)ᵀ*chronologicalMatrix
        (rawNoiseMatrix (p+q-1) p q (1+D*Ac+outputIncrement p x.1) (D*Bc+Polynomial.ofFn q x.2))
      ∀α : EuclideanSpace ℝ (Fin (k+1)),
        c*‖β‖^2*‖α‖^2≤WithLp.ofLp α ⬝ᵥ((Cw*Cwᵀ)*ᵥWithLp.ofLp α) ∧
        WithLp.ofLp α ⬝ᵥ((Cw*Cwᵀ)*ᵥWithLp.ofLp α)≤C*‖β‖^2*‖α‖^2 := by
  let N : EuclideanSpace ℝ (Fin m)→ₗ[ℝ] EuclideanSpace ℝ (Fin m):=Matrix.toEuclideanLin Wᵀ
  have hN : Function.Injective N:=by
    intro x y hxy
    have hh:=congrArg WithLp.ofLp hxy
    change Wᵀ*ᵥWithLp.ofLp x=Wᵀ*ᵥWithLp.ofLp y at hh
    apply WithLp.ofLp_injective
    exact Matrix.mulVec_injective_of_isUnit (by simpa only [Matrix.isUnit_transpose] using hW) hh
  obtain ⟨c,C,hc,hC,hgain⟩:=frozen_weak_covariance_gain N hN p q D Ac Bc
    (fun β=>outputIncrement p (S (Wᵀ*ᵥWithLp.ofLp β)).1)
    (fun β=>Polynomial.ofFn q (S (Wᵀ*ᵥWithLp.ofLp β)).2) hAc hA hB (by omega)
    (fun β=>by simpa only [finitePolynomial] using whitened_strong_numerator p q m k Ac Bc hAc hA hB hsize S hS W (WithLp.ofLp β))
  refine ⟨c,C,hc,hC,?_⟩
  intro e
  let β:=WithLp.toLp 2 (fun i : Fin m=>e (Fin.castAdd (k+1) i))
  let α0:=WithLp.toLp 2 (fun i : Fin (k+1)=>e (Fin.natAdd m i))
  have hx : sourceFiniteParameterMap p q m k Ac Bc S W e=
      S (Wᵀ*ᵥWithLp.ofLp β)+weakCoefficientMap p q k Ac Bc (WithLp.ofLp α0):=rfl
  have hw:=weak_coefficient_realizes p q k Ac Bc hAc hA hB (WithLp.ofLp α0)
  have hxa : outputIncrement p (sourceFiniteParameterMap p q m k Ac Bc S W e).1=
      outputIncrement p (S (Wᵀ*ᵥWithLp.ofLp β)).1+Ac*finitePolynomial α0:=by
    rw [hx]
    change outputIncrement p ((S (Wᵀ*ᵥWithLp.ofLp β)).1+(weakCoefficientMap p q k Ac Bc (WithLp.ofLp α0)).1)=_
    simp only [outputIncrement,map_add,mul_add]
    rw [show X*Polynomial.ofFn p (weakCoefficientMap p q k Ac Bc (WithLp.ofLp α0)).1=Ac*finitePolynomial α0 from hw.1]
  have hxb : Polynomial.ofFn q (sourceFiniteParameterMap p q m k Ac Bc S W e).2=
      Polynomial.ofFn q (S (Wᵀ*ᵥWithLp.ofLp β)).2+Bc*finitePolynomial α0:=by
    rw [hx]
    change Polynomial.ofFn q ((S (Wᵀ*ᵥWithLp.ofLp β)).2+(weakCoefficientMap p q k Ac Bc (WithLp.ofLp α0)).2)=_
    rw [map_add,hw.2]
    rfl
  dsimp only
  rw [hxa,hxb]
  have hh:=hgain β α0
  dsimp only at hh
  simp only [←add_assoc] at hh ⊢
  intro α
  have hlo:=(hh.1).2 (WithLp.ofLp α)
  have hup:=(hh.2).2 (WithLp.ofLp α)
  have hn : WithLp.ofLp α ⬝ᵥWithLp.ofLp α=‖α‖^2:=by
    rw [EuclideanSpace.norm_sq_eq]
    change (WithLp.ofLp α ⬝ᵥWithLp.ofLp α)=∑i,‖WithLp.ofLp α i‖^2
    simp only [Real.norm_eq_abs,sq_abs]
    simp only [dotProduct,pow_two]
  simp only [star_trivial,Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_smul,smul_eq_mul,hn] at hlo hup
  exact ⟨by linarith only [hlo],by linarith only [hup]⟩

end GramCov.RecordMeasure
