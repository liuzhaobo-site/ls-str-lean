import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace GramCov.LiteratureTropp

-- Source: latex/main.tex:464. Numerical choice for the alternative
-- matrix comparison proof; the original lemma only asks for finite constants.
theorem normalized_drift_coefficient_bounds :
    0 ≤ 1-Real.exp (-1) ∧ 1-Real.exp (-1) ≤ 1 := by
  have h := Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)
  constructor <;> linarith [Real.exp_pos (-1)]

theorem inverse_remainder_absorbed :
    (1/31 : ℝ)*(2*(1-Real.exp (-1))^2+2) ≤ Real.exp (-1) := by
  have hb := normalized_drift_coefficient_bounds
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hp : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hl : (1/3 : ℝ) ≤ Real.exp (-1) := by
    nlinarith [Real.exp_pos (-1)]
  nlinarith [sq_nonneg (1-Real.exp (-1)), mul_nonneg hb.1 (sub_nonneg.mpr hb.2)]

end GramCov.LiteratureTropp
