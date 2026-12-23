import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace GramCov

noncomputable def crossEnvelope (L D : ℝ) (n : ℕ) : ℝ :=
  (D + 1 + Real.log (1 + (n : ℝ) / L)) / (L + n)

theorem cross_log_increment (L : ℝ) (hL : 0 < L) (n : ℕ) :
    Real.log (1 + ((n + 1 : ℕ) : ℝ) / L) - Real.log (1 + (n : ℝ) / L)
      ≤ 1 / (L + n) := by
  have hx : 0 < L + (n : ℝ) := add_pos_of_pos_of_nonneg hL (Nat.cast_nonneg n)
  have ha : 0 < 1 + (n : ℝ) / L := by positivity
  have hb : 0 < 1 + ((n + 1 : ℕ) : ℝ) / L := by positivity
  rw [← Real.log_div hb.ne' ha.ne']
  have he : (1 + ((n + 1 : ℕ) : ℝ) / L) / (1 + (n : ℝ) / L) =
      1 + 1 / (L + n) := by
    push_cast
    field_simp
    <;> ring
  rw [he]
  have hi : 0 < 1 + 1 / (L + (n : ℝ)) := by positivity
  have hh := Real.log_le_sub_one_of_pos hi
  linarith

theorem cross_series_step (L D : ℝ) (hL : 1 ≤ L) (hD : 0 ≤ D) (n : ℕ) :
    (D + Real.log (1 + (n : ℝ) / L)) / (L + n)^2 ≤
      2 * (crossEnvelope L D n - crossEnvelope L D (n + 1)) := by
  have hLp : 0 < L := by linarith
  have hx : 0 < L + (n : ℝ) := by positivity
  have hx1 : 1 ≤ L + (n : ℝ) := le_trans hL (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hlog : 0 ≤ Real.log (1 + (n : ℝ) / L) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hi := cross_log_increment L hLp n
  dsimp [crossEnvelope]
  push_cast at *
  apply (le_div_iff₀ hx).mp at hi
  have hp : 0 < (L + (n : ℝ))^2 * (L + (n : ℝ) + 1) := by positivity
  apply (mul_le_mul_right hp).mp
  generalize Real.log (1 + (n : ℝ) / L) = a at *
  generalize Real.log (1 + ((n : ℝ) + 1) / L) = b at *
  field_simp
  nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hi), mul_nonneg (add_nonneg hD hlog) (sub_nonneg.mpr hx1)]

theorem cross_series_partial (L D : ℝ) (hL : 1 ≤ L) (hD : 0 ≤ D) (N : ℕ) :
    (∑ n ∈ Finset.range N, (D + Real.log (1 + (n : ℝ) / L)) / (L + n)^2) ≤
      2 * (crossEnvelope L D 0 - crossEnvelope L D N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hn := cross_series_step L D hL hD N
    linarith

theorem cross_series_bound (L H D : ℝ) (hL : 1 ≤ L) (hH : L ≤ H) (hD : 0 ≤ D) :
    Summable (fun n : ℕ => (D + Real.log (1 + (n : ℝ) / H)) / (L + n)^2) ∧
    (∑' n : ℕ, (D + Real.log (1 + (n : ℝ) / H)) / (L + n)^2) ≤ 2 * (D + 1) / L := by
  have hLp : 0 < L := by linarith
  have hHp : 0 < H := lt_of_lt_of_le hLp hH
  have hnon (n : ℕ) : 0 ≤ (D + Real.log (1 + (n : ℝ) / H)) / (L + n)^2 := by
    apply div_nonneg
    · exact add_nonneg hD (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    · positivity
  have hm (n : ℕ) : (D + Real.log (1 + (n : ℝ) / H)) / (L + n)^2 ≤
      (D + Real.log (1 + (n : ℝ) / L)) / (L + n)^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply add_le_add_left
    apply Real.log_le_log (by positivity)
    gcongr
  have hb (N : ℕ) : (∑ n ∈ Finset.range N,
      (D + Real.log (1 + (n : ℝ) / H)) / (L + n)^2) ≤ 2 * (D + 1) / L := by
    have hp := cross_series_partial L D hL hD N
    have he : 0 ≤ crossEnvelope L D N := by
      apply div_nonneg
      · have hh := Real.log_nonneg (show 1 ≤ 1 + (N : ℝ) / L from le_add_of_nonneg_right (by positivity))
        linarith
      · positivity
    have hzero : crossEnvelope L D 0 = (D + 1) / L := by simp [crossEnvelope]
    rw [hzero] at hp
    calc
      _ ≤ ∑ n ∈ Finset.range N, (D + Real.log (1 + (n : ℝ) / L)) / (L + n)^2 :=
        Finset.sum_le_sum (fun n _ => hm n)
      _ ≤ 2 * (D + 1) / L := by simpa only [mul_div_assoc] using (hp.trans (by linarith))
  have hs := summable_of_sum_range_le hnon hb
  exact ⟨hs, hs.tsum_le_of_sum_range_le hb⟩

end GramCov
