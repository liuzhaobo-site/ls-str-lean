import TAC.Scale10

namespace TAC
open Paper002 Paper002.Moment Matrix Finset Real
set_option maxHeartbeats 1400000

-- main.tex 304–311. In a unit stratum the integer clocks differ by at most one.
theorem clock12 (j : ℕ) (L : ℝ) (hj : 1 ≤ j) (hl : (j:ℝ) ≤ L) (hu : L < (j:ℝ)+1)
    (t : ℕ) : clock9 j t ≤ clock9 L t ∧ clock9 L t ≤ 2*clock9 j t := by
  have h1 : 1 ≤ clock9 j t := (show (1:ℝ) ≤ j by exact_mod_cast hj).trans ((clock_bounds j).2 t).1
  constructor
  · exact Nat.cast_le.mpr (Nat.floor_mono (add_le_add_right hl _))
  have he : clock9 L t ≤ clock9 j t + 1 := by
    let z := log (1+(t:ℝ))
    have hz : 0 ≤ z := log_nonneg (by simp)
    have hL : 0 ≤ L := (Nat.cast_nonneg _).trans hl
    have h : (⌊L+z⌋₊:ℝ) < (⌊(j:ℝ)+z⌋₊:ℝ)+1+1 := by
      linarith only [Nat.floor_le (show 0 ≤ L+z by positivity),Nat.lt_floor_add_one ((j:ℝ)+z),hu]
    have h' : ⌊L+z⌋₊ < ⌊(j:ℝ)+z⌋₊+1+1 := by exact_mod_cast h
    change (⌊L+z⌋₊:ℝ) ≤ (⌊(j:ℝ)+z⌋₊:ℝ)+1
    exact_mod_cast Nat.le_of_lt_succ h'
  linarith

variable (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q) (hi : s.1.2.PosDef)
  (r : ℕ → ℝ) (j : ℕ) (L : ℝ) (hj : 1 ≤ j) (hl : (j:ℝ) ≤ L) (hu : L < (j:ℝ)+1)
include hi hj hl hu

-- main.tex 305–310 (eq:comparison, eq:betapoint). The time-independent
-- term is positive, so division by the larger clock reverses the comparison.
theorem comparison12 (t : ℕ) (x : Vec (p+(q+1))) :
    let A := comparison9 p q θ s r
    energy (A j t) x ≤ energy (A L t) x ∧
    energy (A L t) x ≤ 2*energy (A j t) x ∧
    energy (A L t) x / clock9 L t ≤ energy (A j t) x / clock9 j t ∧
    energy (A L t)⁻¹ x ≤ energy (A j t)⁻¹ x := by
  intro A
  obtain ⟨ha,hb⟩ := clock12 j L hj hl hu t
  have hn (y : Vec (p+(q+1))) : 0 ≤ coordinateSquare y := sum_nonneg fun _ _ => sq_nonneg _
  have hmono (y) : energy (A j t) y ≤ energy (A L t) y := by
    unfold A
    rw [comparison_energy,comparison_energy]
    exact add_le_add_left (mul_le_mul_of_nonneg_right ha (hn y)) _
  refine ⟨hmono x,?_,?_,inverse_quadratic_antitone _ _ (comparison_pos p q θ s hi r j t)
    (comparison_pos p q θ s hi r L t) hmono x⟩
  all_goals
    have hv : 0 ≤ energy s.1.2 x := by simpa [energy] using hi.posSemidef.2 x
    have hbase : 0 ≤ energy s.1.2 x + (∑ i ∈ range t, (ideal9 p q θ s r i ⬝ᵥ x)^2) +
        t*‖Arx.nv p q θ x‖^2 :=
      add_nonneg (add_nonneg hv (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
    unfold A
    rw [comparison_energy,comparison_energy]
  · linarith only [hbase,mul_le_mul_of_nonneg_right hb (hn x)]
  · have h1 : 0 < clock9 j t :=
      (show (0:ℝ) < j by exact_mod_cast (show 0 < j by omega)).trans_le ((clock_bounds j).2 t).1
    rw [div_le_div_iff₀ (h1.trans_le ha) h1]
    linarith only [mul_le_mul_of_nonneg_left ha hbase]

-- main.tex 308–312. Transfer the strict stopping region from L to the
-- integer stratum, and conversely with the original radius.
theorem stopping12 (t : ℕ) (x : Vec (p+(q+1))) (h δ : ℝ) (hd : 0 < δ) :
    let good := fun (b R : ℝ) => h < b ∧
      energy (comparison9 p q θ s r R t) x < b^2*clock9 R t/4
    (good δ L → good (2*δ) j) ∧ (good δ j → good δ L) := by
  intro good
  obtain ⟨ha,_,hn,_⟩ := comparison12 p q θ s hi r j L hj hl hu t x
  obtain ⟨hc,hb⟩ := clock12 j L hj hl hu t
  have h1 : 0 < clock9 j t :=
    (show (0:ℝ) < j by exact_mod_cast (show 0 < j by omega)).trans_le ((clock_bounds j).2 t).1
  constructor
  · rintro ⟨hh,hx⟩
    refine ⟨by linarith,ha.trans_lt (hx.trans_le ?_)⟩
    linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg δ),mul_nonneg (sq_nonneg δ) h1.le]
  · rintro ⟨hh,hx⟩
    have h' := hn.trans_lt ((div_lt_iff₀ h1).mpr (show energy (comparison9 p q θ s r j t) x < δ^2/4 * clock9 j t by linarith))
    exact ⟨hh,by linarith only [(div_lt_iff₀ (h1.trans_le hc)).mp h']⟩
end TAC
