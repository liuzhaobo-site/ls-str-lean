import TAC.Energy11
namespace TAC
open Paper002 Matrix Finset
set_option maxHeartbeats 1000000
-- main.tex 496–519. Apply the stopped energy bounds to each update only once.
theorem weighted11 (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hi : s.1.2.PosDef) (r w c : ℕ → ℝ) (L : ℕ) (δ D : ℝ) (hd : δ ≤ 1)
    (hb : bounds11 p q θ s r w c L δ D) :
    let run := closedRun p q θ s r w
    let h := fun i => leverage (run i).1.2 (closedTrajectory p q θ s r w i)
    let e := closedResidual p q θ s r w
    let A := comparison9 p q θ s r L
    ∀ t, (∀ i < t, h i < δ ∧ energy (A i) ((run i).1.1-θ) < δ^2*clock9 L i/4) →
      (∑ i ∈ range t, h i*(e i+w i)^2) ≤ 4*D*clock9 L t := by
  intro run h e A t ht
  obtain ⟨hw,_,_,_,he⟩ := hb t ht
  have hs : (∑ i ∈ range t, h i*(e i+w i)^2) ≤
      ∑ i ∈ range t, (2*e i^2 + 2*(h i*w i^2)) := by
    apply sum_le_sum
    intro i hii
    have hn : 0 ≤ h i := leverage_nonnegative _ _ (closed_information_positive p q θ s hi r w i)
    have hh : h i ≤ 1 := (ht i (mem_range.mp hii)).1.le.trans hd
    linarith only [mul_nonneg hn (sq_nonneg (e i-w i)),mul_le_mul_of_nonneg_right hh (sq_nonneg (e i))]
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hs
  apply hs.trans
  exact (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)
end TAC
