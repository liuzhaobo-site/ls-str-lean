import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace GramCov
open Filter Matrix
open scoped Topology NNReal ENNReal Matrix.Norms.Operator

theorem stable_spectrum_powers_summable {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (a : A)
    (h : spectralRadius ℂ a < 1) : Summable (fun n : ℕ => ‖a ^ n‖) := by
  obtain ⟨s, hs, hs1⟩ := exists_between h
  have hst : s ≠ ⊤ := ne_top_of_lt hs1
  lift s to ℝ≥0 using hst
  have hspos : 0 < s := by exact ENNReal.coe_pos.mp (lt_of_le_of_lt bot_le hs)
  have hsone : (s : ℝ) < 1 := by exact_mod_cast hs1
  have hsreal : 0 < (s : ℝ) := by exact_mod_cast hspos
  have he := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually
    (gt_mem_nhds hs)
  have hb : ∀ᶠ n : ℕ in atTop, ‖a ^ n‖ ≤ (s : ℝ) ^ n := by
    filter_upwards [he, eventually_gt_atTop 0] with n hn hn0
    have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hr : ‖a ^ n‖ ^ (1 / (n : ℝ)) < (s : ℝ) := by
      exact (ENNReal.ofReal_lt_ofReal_iff hsreal).mp (by simpa using hn)
    have hp := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hr hnp
    rw [← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ 1 hnp.ne',
      Real.rpow_one, Real.rpow_natCast] at hp
    exact hp.le
  apply Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one (le_of_lt hsreal) hsone)
  filter_upwards [hb] with n hn
  simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hn

theorem complexified_noise_power {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (c : Fin d → ℝ) (n : ℕ) :
    ((F.map (algebraMap ℝ ℂ))^n) *ᵥ (fun r => (c r : ℂ)) =
      fun r => (((F^n) *ᵥ c) r : ℂ) := by
  have hp : (F.map (algebraMap ℝ ℂ))^n = (F^n).map (algebraMap ℝ ℂ) :=
    (map_pow (algebraMap ℝ ℂ).mapMatrix F n).symm
  rw [hp]
  ext r
  simp [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]

theorem stable_matrix_impulse_summable {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (c : Fin d → ℝ) (h : spectralRadius ℂ (F.map (algebraMap ℝ ℂ)) < 1) :
    ∀ r : Fin d, Summable (fun n : ℕ => |((F^n) *ᵥ c) r|) := by
  intro r
  have hs := (stable_spectrum_powers_summable (F.map (algebraMap ℝ ℂ)) h).mul_right
    ‖fun j => (c j : ℂ)‖
  apply Summable.of_nonneg_of_le (fun n => abs_nonneg _) _ hs
  intro n
  have hb := (norm_le_pi_norm (((F.map (algebraMap ℝ ℂ))^n) *ᵥ (fun j => (c j : ℂ))) r).trans
    (Matrix.linfty_opNorm_mulVec ((F.map (algebraMap ℝ ℂ))^n) (fun j => (c j : ℂ)))
  rw [complexified_noise_power] at hb
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hb

end GramCov
