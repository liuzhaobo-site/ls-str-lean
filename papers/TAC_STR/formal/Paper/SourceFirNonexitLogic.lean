import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped ENNReal
namespace GramCov.FirCooling

theorem prefix_future_nonexit (e : ℕ→ℝ) (T : ℕ) (δsmall δ : ℝ)
    (hlt : δsmall<δ) (hprefix : ∀n≤T,e n<δsmall)
    (hfuture : ¬ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (e (T+n))) :
    ∀n : ℕ,e n<δ := by
  intro n
  by_cases hn : n≤T
  · exact (hprefix n hn).trans hlt
  · have heq : n=T+(n-T):=by omega
    by_contra he
    apply hfuture
    exact (ENNReal.ofReal_le_ofReal (le_of_not_gt he)).trans
      (by simpa only [←heq] using (le_iSup (fun j : ℕ=>ENNReal.ofReal (e (T+j))) (n-T)))
theorem two_cooling_budgets (a b c : ℝ) :
    16*a/b+(16*a/b+c)=32*a/b+c := by ring
end GramCov.FirCooling
