import Paper.RegressorNoiseAmplitude
import Paper.FrozenParameter
import Paper.EuclideanOperator

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem actual_regressor_noise_convolution (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hB : impulseInputPolynomial p q truth=D*Bc)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (e : Coordinates m (k+1)) (w : ℕ→ℝ)
    (hgain : perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e) (Fin.natAdd p 0)≠0)
    (N : ℕ) :
    let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)
    WithLp.toLp 2 (Paper002.closedPhi p q (fixedStateRun p q truth θ 0 w N) 0)=
      ∑j∈Finset.range (N+1),w j • actualRegressorNoiseCoefficient p q m k D Ac Bc S W (N-j) e := by
  dsimp only
  let x:=actualParameterMap p (q+1) m k Ac Bc S W e
  let θ:=perturbedEstimate p q truth x
  have hh:=fixed_regressor_transfer_identity p q truth θ 0 w hgain N
  dsimp only at hh
  rw [hA,hB,show θ=perturbedEstimate p q truth x from rfl,
    perturbed_output_polynomial,perturbed_input_polynomial,hA,hB] at hh
  simp only [Pi.zero_apply,zero_signal_series,mul_zero,zero_add] at hh
  ext i
  change Paper002.closedPhi p q (fixedStateRun p q truth θ 0 w N) 0 i=_
  rw [hh]
  let P:=regressorNoisePolynomial p q (1+D*Ac+outputIncrement p x.1) (D*Bc+Polynomial.ofFn (q+1) x.2) i
  let H:=(1+D*Ac)*(D*Bc+Polynomial.ofFn (q+1) x.2)-D*Bc*(1+D*Ac+outputIncrement p x.1-1)
  change PowerSeries.coeff N (((P : PowerSeries ℝ)*PowerSeries.mk w)*(H : PowerSeries ℝ)⁻¹)=_
  rw [show ((P : PowerSeries ℝ)*PowerSeries.mk w)*(H : PowerSeries ℝ)⁻¹=
    ((P : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹)*PowerSeries.mk w by ring]
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change _=(PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin (p+(q+1))=>ℝ) i)
    (∑j∈Finset.range (N+1),w j • actualRegressorNoiseCoefficient p q m k D Ac Bc S W (N-j) e)
  simp only [map_sum,map_smul,PiLp.proj,actualRegressorNoiseCoefficient,PiLp.toLp_apply,PowerSeries.coeff_mk,smul_eq_mul]
  rw [←Finset.sum_range_reflect _ (N+1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j≤N:=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel,Nat.sub_sub_self hjN]
  change PowerSeries.coeff (N-j) ((P : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹)*w j=
    w j*PowerSeries.coeff (N-j) ((P : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹)
  ring

theorem causal_vector_noise_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℕ→E) (w : ℕ→ℝ) (ρ C : ℝ) (hρ : 0≤ρ) (hρ1 : ρ≤1) (hC : 0≤C)
    (hzero : g 0=0) (hg : ∀j,‖g j‖≤C*ρ^j) (N : ℕ) :
    ‖∑j∈Finset.range (N+1),w j • g (N-j)‖≤C*(∑j∈Finset.range N,ρ^(N-(j+1))*|w j|) := by
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self,hzero,smul_zero,add_zero]
  calc
    _≤∑j∈Finset.range N,‖w j • g (N-j)‖:=norm_sum_le _ _
    _≤∑j∈Finset.range N,|w j| *(C*ρ^(N-(j+1))):=by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_smul,Real.norm_eq_abs]
      have hjN : j<N:=Finset.mem_range.mp hj
      have hp : ρ^(N-j)≤ρ^(N-(j+1)):=by
        rw [show N-j=(N-(j+1))+1 by omega,pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hρ _) hρ1
      exact mul_le_mul_of_nonneg_left ((hg (N-j)).trans (mul_le_mul_of_nonneg_left hp hC)) (abs_nonneg _)
    _=_:=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j hj;ring

theorem source_frozen_regressor_noise_bound (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧ ∀e : Coordinates m (k+1),‖e‖≤δ→
      ∀(truth : Vec (p+(q+1))) (w : ℕ→ℝ),
      1-impulseOutputPolynomial p q truth=1+D*Ac→impulseInputPolynomial p q truth=D*Bc→
      let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)
      θ (Fin.natAdd p 0)≠0→∀N : ℕ,
      ‖WithLp.toLp 2 (Paper002.closedPhi p q (fixedStateRun p q truth θ 0 w N) 0)‖≤
        C*(∑j∈Finset.range N,ρ^(N-(j+1))*|w j|) := by
  obtain ⟨δ,C,ρ,hδ,hC,hρ,hρ1,hg⟩:=source_regressor_noise_amplitude p q m k D Ac Bc
    hAc hA hB hsize hTrueA hTrueB hmin S hS W
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro e he truth w hmodelA hmodelB
  dsimp only
  intro hgain N
  rw [actual_regressor_noise_convolution p q m k truth D Ac Bc hmodelA hmodelB S W e w hgain N]
  exact causal_vector_noise_bound _ w ρ C hρ.le hρ1.le hC
    (actual_regressor_noise_current_zero p q m k D Ac Bc hAc S W e) (hg e he) N

end GramCov.LocalEnergy
