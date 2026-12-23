import Paper.CrossSeries
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
namespace GramCov
open Filter
open scoped Topology

noncomputable def squareEnvelope (L D : ℝ) (n : ℕ) : ℝ :=
  let u := D + Real.log (1 + (n : ℝ) / L)
  (u^2 + 4*u + 6) / (L + n)

theorem square_series_step (L D : ℝ) (hL : 1 ≤ L) (hD : 0 ≤ D) (n : ℕ) :
    (D + Real.log (1 + (n : ℝ) / L))^2 / (L + n)^2 ≤
      2 * (squareEnvelope L D n - squareEnvelope L D (n+1)) := by
  have hLp : 0 < L := by linarith
  have hx : 0 < L + (n : ℝ) := by positivity
  have hx1 : 1 ≤ L + (n : ℝ) := le_trans hL (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have ha : 0 ≤ Real.log (1 + (n : ℝ) / L) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hinc := cross_log_increment L hLp n
  have hd : 0 ≤ Real.log (1 + ((n+1 : ℕ) : ℝ) / L) - Real.log (1 + (n : ℝ) / L) := by
    apply sub_nonneg.mpr
    apply Real.log_le_log (by positivity)
    gcongr
    exact Nat.le_succ n
  have hi := (le_div_iff₀ hx).mp hinc
  dsimp [squareEnvelope]
  push_cast at *
  generalize Real.log (1 + (n : ℝ) / L) = a at *
  generalize Real.log (1 + ((n : ℝ) + 1) / L) = b at *
  have hd1 : b - a ≤ 1 := by nlinarith
  have hs : (L + (n : ℝ)) * (b - a)^2 ≤ 1 := by
    have hh := mul_le_mul hi hd1 hd (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*(D+a)+4 by linarith)
  have hnum : (D+a)^2 ≤ ((D+a)^2 + 4*(D+a)+6)*(L+(n:ℝ)+1) -
      (L+(n:ℝ))*((D+b)^2+4*(D+b)+6) := by nlinarith
  have hbig := mul_le_mul_of_nonneg_left hnum hx.le
  have hp : 0 < (L + (n : ℝ))^2 * (L + (n : ℝ) + 1) := by positivity
  apply (mul_le_mul_right hp).mp
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (D+a)) (sub_nonneg.mpr hx1)]

theorem square_series_partial (L D : ℝ) (hL : 1 ≤ L) (hD : 0 ≤ D) (N : ℕ) :
    (∑ n ∈ Finset.range N, (D + Real.log (1 + (n : ℝ) / L))^2 / (L + n)^2) ≤
      2 * (squareEnvelope L D 0 - squareEnvelope L D N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hn := square_series_step L D hL hD N
    linarith

theorem square_series_bound (L H D : ℝ) (hL : 1 ≤ L) (hH : L ≤ H) (hD : 0 ≤ D) :
    Summable (fun n : ℕ => (D + Real.log (1 + (n : ℝ) / H))^2 / (L + n)^2) ∧
    (∑' n : ℕ, (D + Real.log (1 + (n : ℝ) / H))^2 / (L + n)^2) ≤
      12 * (D + 1)^2 / L := by
  have hLp : 0 < L := by linarith
  have hHp : 0 < H := lt_of_lt_of_le hLp hH
  have hnon (n : ℕ) : 0 ≤ (D + Real.log (1 + (n : ℝ) / H))^2 / (L + n)^2 := by positivity
  have hm (n : ℕ) : (D + Real.log (1 + (n : ℝ) / H))^2 / (L + n)^2 ≤
      (D + Real.log (1 + (n : ℝ) / L))^2 / (L + n)^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (add_nonneg hD (Real.log_nonneg
      (le_add_of_nonneg_right (by positivity))))
    apply add_le_add_left
    apply Real.log_le_log (by positivity)
    gcongr
  have hb (N : ℕ) : (∑ n ∈ Finset.range N,
      (D + Real.log (1 + (n : ℝ) / H))^2 / (L + n)^2) ≤ 12 * (D + 1)^2 / L := by
    have hp := square_series_partial L D hL hD N
    have he : 0 ≤ squareEnvelope L D N := by
      dsimp [squareEnvelope]
      apply div_nonneg _ (by positivity)
      have ha := Real.log_nonneg (le_add_of_nonneg_right (show 0 ≤ (N : ℝ) / L by positivity))
      positivity
    have hzero : squareEnvelope L D 0 = (D^2+4*D+6) / L := by simp [squareEnvelope]
    rw [hzero] at hp
    calc
      _ ≤ ∑ n ∈ Finset.range N, (D + Real.log (1 + (n : ℝ) / L))^2 / (L + n)^2 :=
        Finset.sum_le_sum (fun n _ => hm n)
      _ ≤ 2 * ((D^2+4*D+6) / L) := by linarith
      _ ≤ 12 * (D + 1)^2 / L := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hLp.le
        nlinarith [sq_nonneg D]
  have hs := summable_of_sum_range_le hnon hb
  exact ⟨hs, hs.tsum_le_of_sum_range_le hb⟩

theorem square_series_normalized_tendsto_zero {ι : Type*} (l : Filter ι)
    (L H D : ι → ℝ) (hL : Tendsto L l atTop)
    (hD : Tendsto (fun i => D i / L i) l (𝓝 0))
    (hdom : ∀ᶠ i in l, 1 ≤ L i ∧ L i ≤ H i ∧ 0 ≤ D i) :
    Tendsto (fun i => (∑' n : ℕ, (D i + Real.log (1 + (n : ℝ) / H i))^2 /
      (L i + n)^2) / L i) l (𝓝 0) := by
  have hi : Tendsto (fun i => (D i + 1) / L i) l (𝓝 0) := by
    simpa only [add_div, zero_add] using hD.add (tendsto_const_nhds.div_atTop hL :
      Tendsto (fun i => (1 : ℝ) / L i) l (𝓝 0))
  apply squeeze_zero' _ _ (by simpa using (hi.pow 2).const_mul 12)
  · filter_upwards [hdom] with i hd
    exact div_nonneg (tsum_nonneg (fun n => by positivity)) (by linarith)
  · filter_upwards [hdom] with i hd
    have hb := div_le_div_of_nonneg_right
      (square_series_bound (L i) (H i) (D i) hd.1 hd.2.1 hd.2.2).2 (by linarith : 0 ≤ L i)
    convert hb using 1 <;> ring

end GramCov
