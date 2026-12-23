import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Paper002

open Filter

theorem failure_probability_contradiction (probability remainder : ℕ → ℝ) (times : ℕ → ℕ)
    (hprobability : Tendsto probability atTop (nhds 1))
    (hremainder : Tendsto remainder atTop (nhds 0))
    (htimes : Tendsto times atTop atTop)
    (hbound : ∀ᶠ n in atTop, probability (times n) ≤ 1 / 2 + remainder n) : False := by
  have hleft := hprobability.comp htimes
  have hright := (tendsto_const_nhds (x := (1 : ℝ) / 2)).add hremainder
  have hle := le_of_tendsto_of_tendsto hleft hright hbound
  norm_num at hle

end Paper002
