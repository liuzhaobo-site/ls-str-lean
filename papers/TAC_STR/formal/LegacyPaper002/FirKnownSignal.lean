import LegacyPaper002.FirProfile
import LegacyPaper002.StableInverse

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment

theorem causal_convolution_bound (g r : ℕ → ℝ) (Y : ℝ) (hY : 0 ≤ Y)
    (hg : Summable (fun n => |g n|)) (hr : ∀ n, |r n| ≤ Y) (n : ℕ) :
    |causalConvolution g r n| ≤ Y*(∑' k, |g k|) := by
  unfold causalConvolution
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), |g (n-j)*r j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (n+1), |g (n-j)| *Y := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hr j) (abs_nonneg _))
    _ = Y*(∑ j ∈ Finset.range (n+1), |g j|) := by
      rw [← Finset.sum_mul,show (∑ j ∈ Finset.range (n+1), |g (n-j)|)=∑ j ∈ Finset.range (n+1), |g j| by
        simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun j => |g j|) (n+1),mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ (fun j _ => abs_nonneg (g j))) hY

noncomputable def firKnownSignal (B : Polynomial ℝ) (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  causalConvolution (fun k => PowerSeries.coeff k (B : PowerSeries ℝ)⁻¹) r n

noncomputable def firKnownRegressor (B : Polynomial ℝ) (r : ℕ → ℝ) (q n : ℕ) : Vec q :=
  fun i => if (i:ℕ) ≤ n then firKnownSignal B r (n-i) else 0

theorem fir_known_signal_equation (B : Polynomial ℝ) (r : ℕ → ℝ)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → (B.map Complex.ofRealHom).eval z ≠ 0) :
    (B : PowerSeries ℝ)*PowerSeries.mk (firKnownSignal B r)=PowerSeries.mk r := by
  have hconst : PowerSeries.constantCoeff (B : PowerSeries ℝ) ≠ 0 := by
    have hz := hB 0 (by simp)
    simpa [← Polynomial.coeff_zero_eq_eval_zero] using hz
  exact inverse_forcing_power_series (B : PowerSeries ℝ) hconst r

theorem fir_known_signal_bound (B : Polynomial ℝ) (r : ℕ → ℝ) (Y : ℝ) (hY : 0 ≤ Y)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → (B.map Complex.ofRealHom).eval z ≠ 0)
    (hr : ∀ n, |r n| ≤ Y) (n : ℕ) :
    |firKnownSignal B r n| ≤ Y*(∑' k, |PowerSeries.coeff k (B : PowerSeries ℝ)⁻¹|) :=
  causal_convolution_bound _ r Y hY (minimum_phase_real_inverse_summable B hB) hr n

theorem fir_known_regressor_bound (B : Polynomial ℝ) (r : ℕ → ℝ) (Y : ℝ) (hY : 0 ≤ Y)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → (B.map Complex.ofRealHom).eval z ≠ 0)
    (hr : ∀ n, |r n| ≤ Y) (q n : ℕ) :
    coordinateSquare (firKnownRegressor B r q n) ≤ q*(Y*(∑' k, |PowerSeries.coeff k (B : PowerSeries ℝ)⁻¹|))^2 := by
  let V := Y*(∑' k, |PowerSeries.coeff k (B : PowerSeries ℝ)⁻¹|)
  have hV : 0 ≤ V := mul_nonneg hY (tsum_nonneg (fun k => abs_nonneg _))
  calc
    _ ≤ ∑ _i : Fin q, V^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hb : |firKnownRegressor B r q n i| ≤ V := by
        unfold firKnownRegressor
        split_ifs
        · exact fir_known_signal_bound B r Y hY hB hr _
        · simpa only [abs_zero] using hV
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (firKnownRegressor B r q n i)) hb 2
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,V]

theorem fir_actual_profile_trace (B : Polynomial ℝ) (r : ℕ → ℝ) (Y ρ : ℝ)
    (hY : 0 ≤ Y) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → (B.map Complex.ofRealHom).eval z ≠ 0)
    (hr : ∀ n, |r n| ≤ Y) (q n : ℕ) :
    Matrix.trace (firProfile ρ (firKnownRegressor B r q) n) ≤
      (q*(Y*(∑' k, |PowerSeries.coeff k (B : PowerSeries ℝ)⁻¹|))^2)/(1-ρ) :=
  fir_profile_trace_bound ρ _ _ hρ hρ1 (fir_known_regressor_bound B r Y hY hB hr q) n

theorem fir_known_signal_measurable {Ω : Type*} [MeasurableSpace Ω] (m : MeasurableSpace Ω)
    (B : Polynomial ℝ) (r : ℕ → Ω → ℝ) (hr : ∀ n, Measurable[m] (r n)) (n : ℕ) :
    Measurable[m] (fun ω => firKnownSignal B (fun j => r j ω) n) := by
  unfold firKnownSignal causalConvolution
  apply Finset.measurable_sum
  intro j hj
  exact (hr j).const_mul _

theorem fir_known_regressor_measurable {Ω : Type*} [MeasurableSpace Ω] (m : MeasurableSpace Ω)
    (B : Polynomial ℝ) (r : ℕ → Ω → ℝ) (hr : ∀ n, Measurable[m] (r n)) (q n : ℕ) :
    Measurable[m] (fun ω => firKnownRegressor B (fun j => r j ω) q n) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : (i:ℕ) ≤ n
  · simpa only [firKnownRegressor,if_pos hi] using fir_known_signal_measurable m B r hr (n-i)
  · simp only [firKnownRegressor,if_neg hi]
    exact measurable_const

end Paper002.Moment
