import Paper.StoppedErrorBudget
set_option autoImplicit false
open Real MeasureTheory
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem nonnegative_tail_series_of_prefix (edge : ℕ) (f : ℕ→ℝ) (B : ℝ)
    (hf : ∀t,0≤f t) (hcap : ∀N : ℕ,(∑t∈Finset.Ico edge N,f t)≤B) :
    Summable (fun t=>if edge≤t then f t else 0) ∧
      (∑'t,if edge≤t then f t else 0)≤B := by
  classical
  have heq (N : ℕ) : (∑t∈Finset.range N,if edge≤t then f t else 0)=∑t∈Finset.Ico edge N,f t:=by
    have hset : (Finset.range N).filter (fun t=>edge≤t)=Finset.Ico edge N:=by ext t;simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico];tauto
    rw [←Finset.sum_filter,hset]
  have hprefix (N : ℕ) : (∑t∈Finset.range N,if edge≤t then f t else 0)≤B:=by rw [heq];exact hcap N
  have hnonneg (t : ℕ) : 0≤(if edge≤t then f t else 0):=by split_ifs;exact hf t;exact le_rfl
  have hs:=summable_of_sum_range_le hnonneg hprefix
  exact ⟨hs,hs.tsum_le_of_sum_range_le hprefix⟩

theorem prefix_error_budget_infinite_series {Ω : Type*} (P : ℕ→Ω→Prop) (f : ℕ→Ω→ℝ) (edge : ℕ) (ω : Ω)
    (hf : ∀t,0≤f t ω) (hP : ∀N,P N ω)
    (hValid : ∀N : ℕ,P N ω→(∑t∈Finset.Ico edge N,f t ω)≤prefixErrorBudget P f edge ω) :
    Summable (fun t=>if edge≤t then f t ω else 0) ∧
      (∑'t,if edge≤t then f t ω else 0)≤prefixErrorBudget P f edge ω := by
  exact nonnegative_tail_series_of_prefix edge (fun t=>f t ω) (prefixErrorBudget P f edge ω) hf (fun N=>hValid N (hP N))
end GramCov.LocalEnergy
