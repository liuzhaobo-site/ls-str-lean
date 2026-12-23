import TAC.Pair11
namespace TAC
open MeasureTheory Paper002 Paper002.Moment Filter Matrix Finset
open scoped MatrixOrder ENNReal ProbabilityTheory Topology
set_option maxHeartbeats 2600000
variable (p q : ℕ) (θ : Vec (p+(q+1)))
-- main.tex 305–313. Positivity, monotonicity and ideal row budget.
theorem row_order11 (s : ClosedState p q) (hi : s.1.2.PosDef) (r : ℕ → ℝ) (L : ℕ) :
    let A := comparison9 p q θ s r L
    let z := ideal9 p q θ s r
    Monotone A ∧ (L:ℝ) • (1:Mat (p+(q+1))) ≤ A 0 ∧
    ∀ n, (∑ j ∈ range n, vecMulVec (z (j+1)) (z (j+1))) ≤ A (n+1) := by
  intro A z
  let D := noiseRow p q θ * (noiseRow p q θ)ᵀ
  have hd : D.PosSemidef := by simpa [D] using Matrix.posSemidef_self_mul_conjTranspose (noiseRow p q θ)
  have hm (i) : 0 ≤ vecMulVec (z i) (z i) := (outer_positive _).nonneg
  have h0 : 0 ≤ (1:Mat (p+(q+1))) := Matrix.PosSemidef.one.nonneg
  have ha (i) : 0 ≤ clock9 L i := (Nat.cast_nonneg L).trans ((clock_bounds L).2 i).1
  have he (t) : A t = s.1.2 + (∑ j ∈ range t, vecMulVec (z j) (z j)) + (t:ℝ) • D +
      clock9 L t • (1:Mat (p+(q+1))) := rfl
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    rw [he,he]
    exact add_le_add (add_le_add (add_le_add le_rfl
      (sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun k _ _ => hm k)))
      (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr hij) hd.nonneg))
      (smul_le_smul_of_nonneg_right ((clock_bounds L).1 hij) h0)
  · rw [he,sum_range_zero,add_zero,Nat.cast_zero,zero_smul,add_zero]
    exact le_add_of_nonneg_of_le hi.posSemidef.nonneg
      (smul_le_smul_of_nonneg_right ((clock_bounds L).2 0).1 h0)
  intro n
  rw [he,sum_range_succ']
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hi.posSemidef.nonneg
    (le_add_of_nonneg_right (hm 0))) (hd.smul (Nat.cast_nonneg _ : (0:ℝ) ≤ ↑(n+1))).nonneg)
    (Matrix.PosSemidef.one.smul (ha _)).nonneg

-- main.tex 358–376. The lagged predictable sum starts at the first positive lag.
theorem lag11 {d : ℕ} (w : ℕ → ℝ) (z : ℕ → Vec d) (t : ℕ) :
    (∑ i ∈ range t, (if i = 0 then (0:ℝ) else w (i-1)) • z i) =
    ∑ i ∈ range (t-1), w i • z (i+1) := by
  cases t with
  | zero => simp
  | succ t => rw [sum_range_succ']; simp
end TAC
