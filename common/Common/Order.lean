import Mathlib.Data.Real.Basic

set_option autoImplicit false

namespace Common

theorem nonneg_add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  exact add_nonneg hx hy

end Common
