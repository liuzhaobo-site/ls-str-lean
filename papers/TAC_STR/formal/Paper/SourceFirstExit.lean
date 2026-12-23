import Paper.SourceMatrixRows
import Paper.SourceStoppedRemainderData
set_option autoImplicit false
set_option maxHeartbeats 8000000
open Matrix MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators MatrixOrder
namespace GramCov.Nonexit

noncomputable def firstFailure {Ω : Type*} (good : ℕ→Ω→Prop) (ω : Ω) : WithTop ℕ := by
  classical
  exact if h : ∃n,¬good n ω then (Nat.find h : WithTop ℕ) else ⊤

theorem first_failure_le {Ω : Type*} (good : ℕ→Ω→Prop) (ω : Ω) (n : ℕ) :
    firstFailure good ω≤(n:WithTop ℕ) ↔ ∃j≤n,¬good j ω := by
  classical
  by_cases h : ∃j,¬good j ω
  · rw [firstFailure,dif_pos h]
    norm_cast
    constructor
    · intro hn
      exact ⟨Nat.find h,hn,Nat.find_spec h⟩
    · rintro ⟨j,hj,hbad⟩
      exact (Nat.find_min' h hbad).trans hj
  · have hn : ¬∃j≤n,¬good j ω:=by
      rintro ⟨j,_,hb⟩
      exact h ⟨j,hb⟩
    simp [firstFailure,h,hn]

theorem first_failure_prefix {Ω : Type*} (good : ℕ→Ω→Prop) (ω : Ω) (n : ℕ) :
    (n:WithTop ℕ)≤firstFailure good ω ↔ ∀j<n,good j ω := by
  classical
  by_cases h : ∃j,¬good j ω
  · rw [firstFailure,dif_pos h]
    norm_cast
    constructor
    · intro hn j hj
      exact not_not.mp (Nat.find_min h (lt_of_lt_of_le hj hn))
    · intro hp
      by_contra hn
      exact Nat.find_spec h (hp _ (lt_of_not_ge hn))
  · simp only [firstFailure,dif_neg h,le_top,true_iff]
    intro j hj
    by_contra hb
    exact h ⟨j,hb⟩

theorem first_failure_stopping {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (good : ℕ→Ω→Prop)
    (hg : ∀n,MeasurableSet[F n] {ω|good n ω}) (n : ℕ) :
    MeasurableSet[F n] {ω|firstFailure good ω≤(n:WithTop ℕ)} := by
  simp only [first_failure_le,Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro j
  by_cases hj : j≤n
  · simpa only [Set.setOf_and,hj,true_and] using ((F.mono hj) _ (hg j).compl)
  · simp only [hj,false_and,Set.setOf_false,MeasurableSet.empty]

theorem first_failure_attained {Ω : Type*} (good : ℕ→Ω→Prop) (ω : Ω)
    (h : ∃j,¬good j ω) :
    ∃n : ℕ,firstFailure good ω=(n:WithTop ℕ) ∧ ¬good n ω ∧ ∀j<n,good j ω := by
  classical
  refine ⟨Nat.find h,?_,Nat.find_spec h,fun j hj=>not_not.mp (Nat.find_min h hj)⟩
  simp only [firstFailure,dif_pos h]

end GramCov.Nonexit
