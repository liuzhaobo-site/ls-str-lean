import Paper.FrozenRegressor
import Paper.QuotientAmplitude
import Paper.FrozenParameter

set_option autoImplicit false
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem actual_frozen_weak_noise_series (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hB : impulseInputPolynomial p q truth=D*Bc)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (V : GramCov.RLS.Mat m)
    (e : Coordinates m (k+1)) (w : ℕ→ℝ)
    (hgain : perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S V e) (Fin.natAdd p 0)≠0) :
    let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S V e)
    (Bc : PowerSeries ℝ)*PowerSeries.mk (fun j : ℕ=>fixedInputSignal p q truth θ 0 w (j:ℤ))-
      (Ac : PowerSeries ℝ)*PowerSeries.mk (fun j : ℕ=>fixedOutputSignal p q truth θ 0 w (j:ℤ))=
        PowerSeries.mk (fun j=>actualWeakCoefficient p (q+1) m k D Ac Bc S V j e)*PowerSeries.mk w := by
  dsimp only
  let x:=actualParameterMap p (q+1) m k Ac Bc S V e
  let θ:=perturbedEstimate p q truth x
  have hh:=actual_fixed_series_solution p q truth θ 0 w hgain
  dsimp only at hh
  rw [hA,hB,show θ=perturbedEstimate p q truth x from rfl,
    perturbed_output_polynomial,perturbed_input_polynomial,hA,hB] at hh
  simp only [zero_signal_series,mul_zero,add_zero] at hh
  rw [hh.1,hh.2]
  have hq : PowerSeries.mk (fun j=>actualWeakCoefficient p (q+1) m k D Ac Bc S V j e)=
      (physicalNumerator Ac Bc (1+D*Ac+outputIncrement p x.1) (D*Bc+Polynomial.ofFn (q+1) x.2) : PowerSeries ℝ)*
        (((1+D*Ac)*(D*Bc+Polynomial.ofFn (q+1) x.2)-D*Bc*(1+D*Ac+outputIncrement p x.1-1) : ℝ[X]) : PowerSeries ℝ)⁻¹ := by
    ext j
    rw [PowerSeries.coeff_mk]
    rfl
  rw [hq]
  simp only [physicalNumerator,Polynomial.coe_sub,Polynomial.coe_mul]
  ring

theorem actual_weak_noise_current_coefficient (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ))) (V : GramCov.RLS.Mat m)
    (e : Coordinates m (k+1)) : actualWeakCoefficient p q m k D Ac Bc S V 0 e=0 := by
  simp only [actualWeakCoefficient,physicalNumerator,PowerSeries.coeff_zero_eq_constantCoeff,
    map_mul,map_sub,Polynomial.constantCoeff_coe,Polynomial.coeff_add,Polynomial.coeff_sub,
    Polynomial.mul_coeff_zero,Polynomial.coeff_one_zero,output_increment_zero_constant,hAc,
    mul_zero,add_zero,sub_self,zero_mul,sub_zero]

theorem causal_noise_coefficient_bound (g w : ℕ→ℝ) (ρ C β : ℝ)
    (hρ : 0<ρ) (hρ1 : ρ≤1) (hC : 0≤C) (hβ : 0≤β) (hzero : g 0=0)
    (hg : ∀j,|g j|≤C*ρ^j*β) (N : ℕ) :
    |PowerSeries.coeff N (PowerSeries.mk g*PowerSeries.mk w)|≤
      C*β*(∑j∈Finset.range N,ρ^(N-(j+1))*|w j|) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  have he : (∑j∈Finset.range (N+1),g j*w (N-j))=
      ∑j∈Finset.range N,g (N-j)*w j := by
    rw [←Finset.sum_range_reflect _ (N+1)]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self,hzero,zero_mul,add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.sub_sub_self (Nat.le_of_lt (Finset.mem_range.mp hj))]
  rw [he]
  calc
    _≤∑j∈Finset.range N,|g (N-j)*w j|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑j∈Finset.range N,C*ρ^(N-(j+1))*β*|w j|:=by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      have hjN : j<N:=Finset.mem_range.mp hj
      have hp : ρ^(N-j)≤ρ^(N-(j+1)) := by
        rw [show N-j=(N-(j+1))+1 by omega,pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hρ.le _) hρ1
      exact mul_le_mul_of_nonneg_right ((hg (N-j)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC) hβ)) (abs_nonneg _)
    _=_:=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j hj;ring

end GramCov.LocalEnergy
