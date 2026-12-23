import Paper.SourceActualRestartInverse
import Paper.B2JointApplication
import Paper.B2FreezeRemainder

set_option autoImplicit false
set_option maxHeartbeats 7500000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators
open Paper002.Moment.BurstWindow

/-- Bounded finite varying taps have only the needed upper energy bound, with the actual finite overlap constant. -/
theorem varying_polynomial_filter_energy (b edge N : ℕ) (hedge : b≤edge)
    (P : ℕ→ℝ[X]) (eps : ℕ→ℝ) (f : ℤ→ℝ) (hf : ∀n : ℕ,f (n:ℤ)=eps n)
    (M : ℝ) (hM : 0≤M)
    (hdegree : ∀t∈Finset.Ico edge N,(P t).natDegree≤b)
    (hcoeff : ∀t∈Finset.Ico edge N,‖WithLp.toLp 2 (fun j : Fin (b+1)=>(P t).coeff j.val)‖≤M) :
    (∑t∈Finset.Ico edge N,(polynomialFilter (P t) f (t:ℤ))^2)≤
      ((b+1:ℕ):ℝ)*M^2*(∑j∈Finset.range N,(eps j)^2) := by
  have hshift (j : Fin (b+1)) : (∑t∈Finset.Ico edge N,(eps (t-j.val))^2)≤∑i∈Finset.range N,(eps i)^2:=by
    let I:=Finset.Ico edge N
    have hi : Set.InjOn (fun t=>t-j.val) (I : Set ℕ):=by
      intro s hs t ht he
      have hs':=Finset.mem_Ico.mp hs
      have ht':=Finset.mem_Ico.mp ht
      have hj:=j.isLt
      change s-j.val=t-j.val at he
      omega
    have hsub : I.image (fun t=>t-j.val)⊆Finset.range N:=by
      intro i hi
      obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hi
      have ht':=Finset.mem_Ico.mp ht
      exact Finset.mem_range.mpr (by omega)
    have hh:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi hnot=>sq_nonneg (eps i))
    rw [Finset.sum_image hi] at hh
    exact hh
  have hterm (t : ℕ) (ht : t∈Finset.Ico edge N) : (polynomialFilter (P t) f (t:ℤ))^2≤
      M^2*∑j : Fin (b+1),(eps (t-j.val))^2:=by
    rw [polynomial_filter_finite_order b (P t) f (t:ℤ) (hdegree t ht)]
    have he (j : Fin (b+1)) : f ((t:ℤ)-(j.val:ℤ))=eps (t-j.val):=by
      have hjt : j.val≤t:=by have ht':=Finset.mem_Ico.mp ht;have hj:=j.isLt;omega
      rw [←Int.ofNat_sub hjt,hf]
    simp_rw [he]
    have hh:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin (b+1)=>(P t).coeff j.val)
      (fun j : Fin (b+1)=>eps (t-j.val))
    have hc:=pow_le_pow_left₀ (norm_nonneg _) (hcoeff t ht) 2
    rw [EuclideanSpace.norm_sq_eq] at hc
    simp only [PiLp.toLp_apply,Real.norm_eq_abs,sq_abs] at hc
    exact hh.trans (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg (fun j hj=>sq_nonneg _)))
  calc
    _≤∑t∈Finset.Ico edge N,M^2*∑j : Fin (b+1),(eps (t-j.val))^2:=Finset.sum_le_sum hterm
    _=M^2*∑j : Fin (b+1),∑t∈Finset.Ico edge N,(eps (t-j.val))^2:=by rw [←Finset.mul_sum,Finset.sum_comm]
    _≤M^2*∑_j : Fin (b+1),∑i∈Finset.range N,(eps i)^2:=mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun j hj=>hshift j)) (sq_nonneg M)
    _=_:=by simp;ring

/-- The fixed initial and terminal lag rows cost at most edge times the actual small-ball bound. -/
theorem shifted_prefix_energy_upper (v : ℕ→ℝ) (b edge N : ℕ) (hedge : b≤edge)
    (M : ℝ) (hM : 0≤M) (hbound : ∀j<N,v j≤M) :
    (∑j∈Finset.range N,v j)≤(∑t∈Finset.Ico edge N,v (t-b))+(edge:ℝ)*M := by
  let I:=Finset.Ico edge N
  let J:=I.image (fun t=>t-b)
  have hi : Set.InjOn (fun t=>t-b) (I : Set ℕ):=by
    intro s hs t ht he
    have hs':=Finset.mem_Ico.mp hs
    have ht':=Finset.mem_Ico.mp ht
    change s-b=t-b at he
    omega
  have hsub : J⊆Finset.range N:=by
    intro j hj
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hj
    have ht':=Finset.mem_Ico.mp ht
    exact Finset.mem_range.mpr (by omega)
  have hcJ : J.card=N-edge:=by
    rw [Finset.card_image_of_injOn hi]
    exact Nat.card_Ico edge N
  have hc : (Finset.range N\J).card≤edge:=by
    rw [Finset.card_sdiff_of_subset hsub,Finset.card_range,hcJ]
    omega
  have hmiss : (∑j∈Finset.range N\J,v j)≤(edge:ℝ)*M:=by
    have hh : (∑j∈Finset.range N\J,v j)≤(∑_j∈Finset.range N\J,M):=Finset.sum_le_sum
      (fun j hj=>hbound j (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1))
    simp only [Finset.sum_const,nsmul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hM)
  have hsplit:=Finset.sum_sdiff hsub (f:=v)
  have himage : (∑j∈J,v j)=∑t∈I,v (t-b):=Finset.sum_image hi
  rw [himage] at hsplit
  linarith only [hsplit,hmiss]

/-- The actual H_f coefficients are bounded on the real Euclidean error ball, so the source filtered residual is bounded by the real unweighted loss. -/
theorem source_actual_annihilator_residual_upper (p q d : ℕ) (A B : ℝ[X])
    (hA : (A-1).natDegree≤p) (hB : B.natDegree<q)
    (T : Vec d→ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ))) (δ : ℝ) (hδ : 0≤δ) :
    ∃Cf : ℝ,0≤Cf ∧ ∀(e : ℕ→Vec d) (Y U R : ℤ→ℝ) (eps : ℕ→ℝ) (edge N : ℕ),
      p+q-1≤edge→(∀j<N,‖WithLp.toLp 2 (e j)‖≤δ)→
      (∀n : ℕ,frozenCEResidual A B Y U R (n:ℤ)=eps n)→
      (∑t∈Finset.Ico edge N,(actualFilteredResidual p q d A B T e Y U R t)^2)≤
        Cf*(∑j∈Finset.range N,(eps j)^2) := by
  let TE : EuclideanSpace ℝ (Fin d)→ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ)):=
    T.comp (WithLp.linearEquiv 2 ℝ (Fin d→ℝ)).toLinearMap
  obtain ⟨M,hM,hcoeff⟩:=actual_annihilator_coefficients_uniform (p+q-1) p q A B TE δ hδ
  refine ⟨((p+q-1+1:ℕ):ℝ)*M^2,by positivity,?_⟩
  intro e Y U R eps edge N hedge hsmall hres
  exact varying_polynomial_filter_energy (p+q-1) edge N hedge
    (actualFrozenAnnihilator p q d A B T e) eps (frozenCEResidual A B Y U R) hres M hM.le
    (fun t ht=>actual_annihilator_degree p q A B hA hB (T (e (t-(p+q-1)))))
    (fun t ht=>hcoeff (WithLp.toLp 2 (e (t-(p+q-1)))) (hsmall _ (by have hh:=Finset.mem_Ico.mp ht;omega)))

end GramCov.RecordMeasure
