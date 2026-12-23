import TAC.FirJoin8
import TAC.Stopped
namespace TAC.Fir9
open Paper002 Paper002.Moment Matrix MeasureTheory Set
-- main.tex 618. The first strictly violating row, with the endpoint retained.
theorem stopping {Ω : Type*} [m : MeasurableSpace Ω] {d : ℕ} (F : Filtration ℕ m)
    (v z : ℕ → Ω → Vec d) (H : ℕ → Ω → Mat d) (δ : ℝ)
    (hv : ∀ j, Measurable[F j] (v j)) (hz : ∀ j, Measurable[F 0] (z j))
    (hh : ∀ j, Measurable[F 0] (H j)) :
    ∃ S : Ω → WithTop ℕ, (∀ n : ℕ, MeasurableSet[F n] {ω | S ω ≤ (n : WithTop ℕ)}) ∧
      ∀ (n : ℕ) ω, (n : WithTop ℕ) ≤ S ω ↔
        ∀ j < n, ∀ a, (a ⬝ᵥ (v j ω-z j ω))^2 ≤ δ*energy (H j ω) a := by
  classical
  let good := fun (x : Vec d × Mat d) => ∀ a, (a ⬝ᵥ x.1)^2 ≤ δ*energy x.2 a
  have hc : IsClosed {x | good x} := by
    simp only [good,setOf_forall]
    apply isClosed_iInter
    intro a
    unfold energy dotProduct mulVec
    apply isClosed_le <;> fun_prop
  let p := fun ω j => ¬ good (v j ω-z j ω,H j ω)
  let S := fun ω => if h : ∃ j, p ω j then (Nat.find h : WithTop ℕ) else ⊤
  have hs (n : ℕ) ω : (n : WithTop ℕ) ≤ S ω ↔ ∀ j < n, good (v j ω-z j ω,H j ω) := by
    unfold S
    split
    · next h =>
      refine (WithTop.coe_le_coe (a := n) (b := Nat.find h)).trans ?_
      exact ⟨fun hn j hj => not_not.mp (Nat.find_min h (hj.trans_le hn)), fun hu =>
        le_of_not_gt fun ht => Nat.find_spec h (hu _ ht)⟩
    · next h => exact ⟨fun _ j _ => not_not.mp (fun hp => h ⟨j,hp⟩),fun _ => le_top⟩
  refine ⟨S,?_,hs⟩
  intro n
  have he : {ω | S ω ≤ (n : WithTop ℕ)} =
      (⋂ j : Fin (n+1), {ω | good (v j ω-z j ω,H j ω)})ᶜ := by
    ext ω
    simp only [mem_setOf_eq,mem_compl_iff,mem_iInter]
    rw [← not_lt,show (n : WithTop ℕ) < S ω ↔ ((n+1:ℕ) : WithTop ℕ) ≤ S ω from
      ⟨FirStoppedScore.next_le_stopping (S ω) n, fun h => lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) h⟩,
      hs]
    exact not_congr ⟨fun h j => h j j.isLt, fun h j hj => h ⟨j,hj⟩⟩
  rw [he]
  apply MeasurableSet.compl
  apply MeasurableSet.iInter
  intro j
  exact ((((hv j).mono (F.mono (Nat.le_of_lt_succ j.isLt)) le_rfl).sub
    ((hz j).mono (F.mono (Nat.zero_le n)) le_rfl)).prodMk
    ((hh j).mono (F.mono (Nat.zero_le n)) le_rfl)) hc.measurableSet
end TAC.Fir9
