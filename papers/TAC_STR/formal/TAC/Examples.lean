import LegacyPaper002.ClosedLoop
namespace TAC
open Paper002 Matrix
-- main.tex 159–160. All FIR orders, arbitrary noise, prior and true coefficients.
theorem fir_zero (q : ℕ) (truth : Vec (0+(q+1))) (s : ClosedState 0 q)
    (hu : ∀ j < q, s.2.2 j = 0) (w : ℕ → ℝ) (n : ℕ) :
    let S := closedRun 0 q truth s (fun _ => 0) w
    (S n).1 = s.1 ∧ (∀ j < q, (S n).2.2 j = 0) ∧
    closedTrajectory 0 q truth s (fun _ => 0) w n = 0 ∧
    (∑ i ∈ Finset.range n, closedResidual 0 q truth s (fun _ => 0) w i ^ 2) = 0 := by
  intro S
  have step (x : ClosedState 0 q) (hx : ∀ j < q, x.2.2 j = 0) :
      closedInput 0 q x 0 = 0 ∧ closedPhi 0 q x 0 = 0 := by
    have hr : closedRegressor 0 q x 0 = 0 := by
      simp only [closedRegressor,Fin.append_left_nil]
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · exact hx j (by have h : j.val < 0 + q := j.isLt; omega)
    have hi : closedInput 0 q x 0 = 0 := by simp [closedInput,hr]
    exact ⟨hi,by rw [closedPhi,hi,hr]⟩
  induction n with
  | zero => exact ⟨rfl,hu,(step s hu).2,by simp⟩
  | succ n ih =>
    obtain ⟨he,hh,hp,hr⟩ := ih
    obtain ⟨hi,hφ⟩ := step (S n) hh
    have hnext : ∀ j < q, (S (n+1)).2.2 j = 0 := by
      intro j hj
      change pushHistory (closedInput 0 q (S n) 0) (S n).2.2 j = 0
      cases j with
      | zero => exact hi
      | succ j => exact hh j (by omega)
    refine ⟨?_,hnext,(step _ hnext).2,?_⟩
    · change (update (S n).1.2 (S n).1.1 (closedPhi 0 q (S n) 0) _,
        informationNext (S n).1.2 (closedPhi 0 q (S n) 0)) = s.1
      simp [hφ,he,update,informationNext,leverage]
    · rw [Finset.sum_range_succ,hr]
      simp [closedResidual,hp]
end TAC
