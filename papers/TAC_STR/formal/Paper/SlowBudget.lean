import Paper.SourceWeightedLS
import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false
set_option maxHeartbeats 3000000
open Real Filter MeasureTheory Set
open scoped Topology BigOperators
namespace GramCov.LocalEnergy

noncomputable def budgetMajorant (R : ℕ→ℝ) (n : ℕ) : ℝ :=
  (n+1:ℝ)+∑i∈Finset.range (n+1),|R i|

noncomputable def budgetStage (R : ℕ→ℝ) (x : ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (fun n=>(n+1:ℝ)*budgetMajorant R n≤x) ⌊x⌋₊

noncomputable def slowBudget (R : ℕ→ℝ) (x : ℝ) : ℝ:=budgetMajorant R (budgetStage R x)

theorem budget_majorant_bounds (R : ℕ→ℝ) (n : ℕ) :
    (n+1:ℝ)≤budgetMajorant R n ∧ R n≤budgetMajorant R n := by
  have hs : 0≤∑i∈Finset.range (n+1),|R i|:=Finset.sum_nonneg (fun i hi=>abs_nonneg _)
  have hn : |R n|≤∑i∈Finset.range (n+1),|R i|:=Finset.single_le_sum (f:=fun i=>|R i|)
    (fun i hi=>abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  dsimp only [budgetMajorant]
  constructor
  · linarith
  · linarith [le_abs_self (R n),(Nat.cast_nonneg n : 0≤(n:ℝ))]

theorem budget_majorant_monotone (R : ℕ→ℝ) : Monotone (budgetMajorant R) := by
  intro n m hnm
  have hs : (∑i∈Finset.range (n+1),|R i|)≤∑i∈Finset.range (m+1),|R i|:=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hnm 1)) (fun i hi hni=>abs_nonneg _)
  dsimp only [budgetMajorant]
  exact add_le_add (by exact_mod_cast Nat.add_le_add_right hnm 1) hs

theorem budget_stage_measurable (R : ℕ→ℝ) : Measurable (budgetStage R) := by
  classical
  have h : Measurable (fun x : ℝ×ℕ=>Nat.findGreatest (fun n=>(n+1:ℝ)*budgetMajorant R n≤x.1) x.2):=
    measurable_from_prod_countable_left (fun N=>measurable_findGreatest (fun k hk=>measurableSet_le measurable_const measurable_id))
  exact h.comp (measurable_id.prodMk Nat.measurable_floor)

theorem budget_stage_tendsto (R : ℕ→ℝ) : Tendsto (budgetStage R) atTop atTop := by
  classical
  refine tendsto_atTop.2 (fun n=>?_)
  filter_upwards [eventually_ge_atTop (max ((n:ℝ)+1) ((n+1:ℝ)*budgetMajorant R n))] with x hx
  have hnx : (n:ℝ)≤x:=by linarith [le_trans (le_max_left _ _) hx]
  have hn : n≤⌊x⌋₊:=Nat.le_floor hnx
  exact Nat.le_findGreatest hn ((le_max_right _ _).trans hx)

theorem slow_budget_measurable (R : ℕ→ℝ) : Measurable (slowBudget R) := by
  exact (measurable_of_countable (budgetMajorant R)).comp (budget_stage_measurable R)

theorem slow_budget_nonnegative (R : ℕ→ℝ) (x : ℝ) : 0≤slowBudget R x :=
  (by positivity : 0≤(budgetStage R x+1:ℝ)).trans (budget_majorant_bounds R _).1

theorem slow_budget_tendsto_atTop (R : ℕ→ℝ) : Tendsto (slowBudget R) atTop atTop := by
  have h : Tendsto (fun x=>(budgetStage R x:ℝ)+1) atTop atTop:=
    by
      have hc : Tendsto (fun x=>(budgetStage R x:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp (budget_stage_tendsto R)
      exact tendsto_atTop_mono (fun x=>by linarith : ∀x : ℝ,(budgetStage R x:ℝ)≤(budgetStage R x:ℝ)+1) hc
  exact tendsto_atTop_mono (fun x=>(budget_majorant_bounds R (budgetStage R x)).1) h

theorem slow_budget_ratio_zero (R : ℕ→ℝ) : Tendsto (fun x=>slowBudget R x/x) atTop (𝓝 0) := by
  classical
  have hs : Tendsto (fun x=>(budgetStage R x:ℝ)+1) atTop atTop:=
    by
      have hc : Tendsto (fun x=>(budgetStage R x:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp (budget_stage_tendsto R)
      exact tendsto_atTop_mono (fun x=>by linarith : ∀x : ℝ,(budgetStage R x:ℝ)≤(budgetStage R x:ℝ)+1) hc
  have hi : Tendsto (fun x=>1/((budgetStage R x:ℝ)+1)) atTop (𝓝 0):=by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp hs
  apply squeeze_zero' _ _ hi
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact div_nonneg (slow_budget_nonnegative R x) hx.le
  · filter_upwards [eventually_ge_atTop (max 1 (budgetMajorant R 0))] with x hx
    have hxp : 0<x:=zero_lt_one.trans_le ((le_max_left _ _).trans hx)
    have h0 : (0+1:ℝ)*budgetMajorant R 0≤x:=by simpa using (le_max_right 1 (budgetMajorant R 0)).trans hx
    have hSpec : (budgetStage R x+1:ℝ)*slowBudget R x≤x:=by
      exact Nat.findGreatest_spec (P:=fun n=>(n+1:ℝ)*budgetMajorant R n≤x) (Nat.zero_le ⌊x⌋₊) (by simpa only [Nat.cast_zero,zero_add,one_mul] using h0)
    have hsp : 0<(budgetStage R x:ℝ)+1:=by positivity
    exact (div_le_div_iff₀ hxp hsp).mpr (by simpa only [one_mul,mul_one,mul_comm] using hSpec)

theorem slow_budget_eventually_dominates (R : ℕ→ℝ) (n : ℕ) :
    ∀ᶠx in atTop,R n≤slowBudget R x := by
  filter_upwards [(budget_stage_tendsto R).eventually (eventually_ge_atTop n)] with x hx
  exact (budget_majorant_bounds R n).2.trans (budget_majorant_monotone R hx)

end GramCov.LocalEnergy
