import Paper.WeakRegressorLags

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem causal_shifted_noise_bound (g w : ℕ→ℝ) (ρ C β : ℝ)
    (hρ : 0<ρ) (hρ1 : ρ≤1) (hC : 0≤C) (hβ : 0≤β) (hzero : g 0=0)
    (hg : ∀j,|g j|≤C*ρ^j*β) (i N : ℕ) :
    |PowerSeries.coeff N (PowerSeries.X^i*(PowerSeries.mk g*PowerSeries.mk w))|≤
      (C*(ρ⁻¹)^i)*β*(∑j∈Finset.range N,ρ^(N-(j+1))*|w j|) := by
  let f:=fun j=>PowerSeries.coeff j (PowerSeries.X^i*PowerSeries.mk g)
  have hf : PowerSeries.mk f=PowerSeries.X^i*PowerSeries.mk g:=by ext j;rw [PowerSeries.coeff_mk]
  have hf0 : f 0=0:=by
    dsimp only [f]
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hi : i≤0
    · have hi0 : i=0:=Nat.eq_zero_of_le_zero hi
      simp only [hi0,Nat.sub_self,PowerSeries.coeff_mk,hzero,ite_self]
    · rw [if_neg hi]
  have hfi : ∀j,|f j|≤(C*(ρ⁻¹)^i)*ρ^j*β:=by
    intro j
    dsimp only [f]
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hi : i≤j
    · rw [if_pos hi,PowerSeries.coeff_mk]
      have hr : (ρ⁻¹)^i*ρ^j=ρ^(j-i):=by
        rw [show j=(j-i)+i by omega,pow_add,inv_pow]
        field_simp [hρ.ne'] <;> simp only [Nat.add_sub_cancel]
      exact (hg (j-i)).trans_eq (by rw [←hr];ring)
    · rw [if_neg hi,abs_zero]
      positivity
  have hh:=causal_noise_coefficient_bound f w ρ (C*(ρ⁻¹)^i) β hρ hρ1 (by positivity) hβ hf0 hfi N
  rw [hf,mul_assoc] at hh
  exact hh

theorem source_frozen_weak_vector_bound (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (V : GramCov.RLS.Mat m) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧ ∀e : Coordinates m (k+1),‖e‖≤δ→
      ∀(truth : Vec (p+(q+1))) (w : ℕ→ℝ),
      1-impulseOutputPolynomial p q truth=1+D*Ac→impulseInputPolynomial p q truth=D*Bc→
      let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S V e)
      θ (Fin.natAdd p 0)≠0→∀N : ℕ,
      ‖WithLp.toLp 2 ((weakAppendMatrix p (q+1) k Ac Bc)ᵀ*ᵥ
        Paper002.closedPhi p q (fixedStateRun p q truth θ 0 w N) 0)‖≤
        C*‖e.1‖*(∑j∈Finset.range N,ρ^(N-(j+1))*|w j|) := by
  obtain ⟨δ,C,ρ,hδ,hC,hρ,hρ1,hg⟩:=actual_weak_coefficient_amplitude p (q+1) m k D Ac Bc
    hAc hA hB hsize hTrueA hTrueB hmin S hS V
  let K:=∑i : Fin (k+1),(ρ⁻¹)^i.val
  have hK : 0≤K:=Finset.sum_nonneg (fun i hi=>pow_nonneg (inv_nonneg.mpr hρ.le) _)
  refine ⟨δ,((k+2:ℕ):ℝ)*C*K,ρ,hδ,by positivity,hρ,hρ1,?_⟩
  intro e he truth w hmodelA hmodelB
  dsimp only
  intro hgain N
  let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S V e)
  let v:=∑j∈Finset.range N,ρ^(N-(j+1))*|w j|
  have hv : 0≤v:=Finset.sum_nonneg (fun j hj=>mul_nonneg (pow_nonneg hρ.le _) (abs_nonneg _))
  have hcoord (i : Fin (k+1)) :
      |((weakAppendMatrix p (q+1) k Ac Bc)ᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ 0 w N) 0) i|≤
        (C*K)*‖e.1‖*v:=by
    rw [actual_weak_append_noise_series p q m k truth D Ac Bc hmodelA hmodelB hAc hA hB S V e w hgain N i]
    have hh:=causal_shifted_noise_bound (fun j=>actualWeakCoefficient p (q+1) m k D Ac Bc S V j e) w ρ C ‖e.1‖
      hρ hρ1.le hC (norm_nonneg _) (actual_weak_noise_current_coefficient p (q+1) m k D Ac Bc hAc S V e)
      (hg e he) i.val N
    have hi : (ρ⁻¹)^i.val≤K:=Finset.single_le_sum (fun j hj=>pow_nonneg (inv_nonneg.mpr hρ.le) _) (Finset.mem_univ i)
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi hC) (norm_nonneg _)) hv)
  have hh:=finite_coordinate_norm_bound
    (WithLp.toLp 2 ((weakAppendMatrix p (q+1) k Ac Bc)ᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ 0 w N) 0))
    ((C*K)*‖e.1‖*v) (by positivity) (fun i=>by simpa only [PiLp.toLp_apply] using hcoord i)
  exact hh.trans_eq (by push_cast;ring)

end GramCov.LocalEnergy
