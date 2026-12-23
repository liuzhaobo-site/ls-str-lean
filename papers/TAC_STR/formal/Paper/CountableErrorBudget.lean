import Paper.B2JointApplication
set_option autoImplicit false
open MeasureTheory Set
open scoped Classical
namespace GramCov.LocalEnergy

noncomputable def countableErrorBudget {Ω : Type*} (A : ℕ→Set Ω) (ω : Ω) : ℕ :=
  Nat.find (show ∃n : ℕ,(∀k,ω∉A k)∨ω∈A n from by
    by_cases h : ∃n,ω∈A n
    · obtain ⟨n,hn⟩:=h;exact ⟨n,Or.inr hn⟩
    · exact ⟨0,Or.inl (by simpa only [not_exists] using h)⟩)

theorem countable_error_budget_measurable {Ω : Type*} [MeasurableSpace Ω]
    (A : ℕ→Set Ω) (hA : ∀n,MeasurableSet (A n)) : Measurable (countableErrorBudget A) := by
  unfold countableErrorBudget
  apply measurable_find
  intro n
  convert (MeasurableSet.iInter (fun k=>(hA k).compl)).union (hA n) using 1
  ext ω
  simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_iInter,Set.mem_compl_iff]

theorem countable_error_budget_valid {Ω : Type*} (A : ℕ→Set Ω) (ω : Ω) (h : ∃n,ω∈A n) :
    ω∈A (countableErrorBudget A ω) := by
  have hh:=Nat.find_spec (show ∃n : ℕ,(∀k,ω∉A k)∨ω∈A n from by
    obtain ⟨n,hn⟩:=h;exact ⟨n,Or.inr hn⟩)
  change (∀k,ω∉A k)∨ω∈A (countableErrorBudget A ω) at hh
  rcases hh with hh|hh
  · obtain ⟨n,hn⟩:=h;exact False.elim (hh n hn)
  · exact hh

theorem countable_error_budget_le {Ω : Type*} (A : ℕ→Set Ω) (ω : Ω) (n : ℕ) (h : ω∈A n) :
    countableErrorBudget A ω≤n := by
  exact Nat.find_min' _ (Or.inr h)
end GramCov.LocalEnergy
