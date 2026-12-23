import LegacyPaper002.ClassicalLS
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Inverse

set_option autoImplicit false

namespace Paper002

open Filter Asymptotics

noncomputable def positiveExtension (y : ℤ → ℝ) (k : ℤ) : ℝ := if 0 < k then y k else 0
noncomputable def nonnegativeExtension (u : ℤ → ℝ) (k : ℤ) : ℝ := if 0 ≤ k then u k else 0

noncomputable def initialCorrection (p q : ℕ) (a b : ℕ → ℝ)
    (y u : ℤ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range p, a i * (if (n : ℤ) - i ≤ 0 then y ((n : ℤ) - i) else 0)) -
    ∑ j ∈ Finset.range q, b j * (if (n : ℤ) - j < 0 then u ((n : ℤ) - j) else 0)

theorem output_history_split (y : ℤ → ℝ) (k : ℤ) :
    y k = positiveExtension y k + (if k ≤ 0 then y k else 0) := by
  by_cases h : 0 < k <;> simp [positiveExtension, h, le_of_not_gt, not_le_of_gt]

theorem input_history_split (u : ℤ → ℝ) (k : ℤ) :
    u k = nonnegativeExtension u k + (if k < 0 then u k else 0) := by
  by_cases h : 0 ≤ k <;> simp [nonnegativeExtension, h, lt_of_not_ge, not_lt_of_ge]

theorem initial_correction_plant_identity (p q : ℕ) (a b : ℕ → ℝ)
    (y u : ℤ → ℝ) (w : ℕ → ℝ) (n : ℕ)
    (hplant : y ((n : ℤ) + 1) + (∑ i ∈ Finset.range p, a i * y ((n : ℤ) - i)) =
      (∑ j ∈ Finset.range q, b j * u ((n : ℤ) - j)) + w n) :
    (∑ j ∈ Finset.range q, b j * nonnegativeExtension u ((n : ℤ) - j)) =
      positiveExtension y ((n : ℤ) + 1) +
        (∑ i ∈ Finset.range p, a i * positiveExtension y ((n : ℤ) - i)) - w n +
          initialCorrection p q a b y u n := by
  have hy : (∑ i ∈ Finset.range p, a i * y ((n : ℤ) - i)) =
      (∑ i ∈ Finset.range p, a i * positiveExtension y ((n : ℤ) - i)) +
        ∑ i ∈ Finset.range p, a i * (if (n : ℤ) - i ≤ 0 then y ((n : ℤ) - i) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_add, ← output_history_split]
  have hu : (∑ j ∈ Finset.range q, b j * u ((n : ℤ) - j)) =
      (∑ j ∈ Finset.range q, b j * nonnegativeExtension u ((n : ℤ) - j)) +
        ∑ j ∈ Finset.range q, b j * (if (n : ℤ) - j < 0 then u ((n : ℤ) - j) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_add, ← input_history_split]
  rw [positiveExtension, if_pos (by omega : (0 : ℤ) < n + 1)]
  dsimp [initialCorrection]
  linarith

theorem initial_correction_support (p q : ℕ) (a b : ℕ → ℝ)
    (y u : ℤ → ℝ) (n : ℕ) (hn : max p (q - 1) ≤ n) :
    initialCorrection p q a b y u n = 0 := by
  have hy : (∑ i ∈ Finset.range p, a i * (if (n : ℤ) - i ≤ 0 then y ((n : ℤ) - i) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hnot : ¬(n : ℤ) - i ≤ 0 := by omega
    simp [hnot]
  have hu : (∑ j ∈ Finset.range q, b j * (if (n : ℤ) - j < 0 then u ((n : ℤ) - j) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hnot : ¬(n : ℤ) - j < 0 := by omega
    simp [hnot]
  simp only [initialCorrection, hy, hu, sub_self]

theorem initial_correction_initial_data (p q : ℕ) (a b : ℕ → ℝ)
    (y u y' u' : ℤ → ℝ)
    (hy : ∀ k ≤ 0, y k = y' k) (hu : ∀ k < 0, u k = u' k) (n : ℕ) :
    initialCorrection p q a b y u n = initialCorrection p q a b y' u' n := by
  unfold initialCorrection
  congr 1 <;> apply Finset.sum_congr rfl
  · intro i _
    split_ifs with h
    · rw [hy _ h]
    · rfl
  · intro j _
    split_ifs with h
    · rw [hu _ h]
    · rfl

noncomputable def causalConvolution (g H : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), g (n - j) * H j

theorem finite_forcing_convolution (g H : ℕ → ℝ) (m n : ℕ)
    (hH : ∀ j, m ≤ j → H j = 0) (hm : m ≤ n + 1) :
    causalConvolution g H n = ∑ j ∈ Finset.range m, g (n - j) * H j := by
  symm
  apply Finset.sum_subset (Finset.range_mono hm)
  intro j _ hj
  have hj' : m ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
  simp [hH j hj']

theorem finite_forcing_summable {g H : ℕ → ℝ} (m : ℕ)
    (hg : Summable (fun n => |g n|)) (hH : ∀ j, m ≤ j → H j = 0) :
    Summable (fun n => |causalConvolution g H n|) := by
  have hmajor : Summable (fun n => ∑ j ∈ Finset.range m, |g (n + (m - j))| * |H j|) := by
    apply summable_sum
    intro j _
    exact ((summable_nat_add_iff (m - j)).mpr hg).mul_right |H j|
  apply (summable_nat_add_iff m).mp
  apply hmajor.of_nonneg_of_le (fun n => abs_nonneg _)
  intro n
  rw [finite_forcing_convolution g H m (n + m) hH (by omega)]
  calc
    |∑ j ∈ Finset.range m, g (n + m - j) * H j| ≤
        ∑ j ∈ Finset.range m, |g (n + m - j) * H j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range m, |g (n + (m - j))| * |H j| := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Nat.add_sub_assoc (Finset.mem_range.mp hj).le, abs_mul]

theorem summable_abs_square {h : ℕ → ℝ} (hh : Summable (fun n => |h n|)) :
    Summable (fun n => h n ^ 2) := by
  have hbound (n : ℕ) : |h n| ≤ ∑' k, |h k| := hh.le_tsum n (fun k _ => abs_nonneg _)
  apply (hh.mul_left (∑' k, |h k|)).of_nonneg_of_le (fun n => sq_nonneg _)
  intro n
  have hb := mul_le_mul_of_nonneg_right (hbound n) (abs_nonneg (h n))
  simpa only [← pow_two, sq_abs] using hb

theorem finite_history_transient_energy (p q : ℕ) (a b g : ℕ → ℝ)
    (y u : ℤ → ℝ) (hg : Summable (fun n => |g n|)) :
    Summable (fun n => causalConvolution g (initialCorrection p q a b y u) n ^ 2) ∧
    ∀ N, (∑ n ∈ Finset.range N, causalConvolution g (initialCorrection p q a b y u) n ^ 2) ≤
      ∑' n, causalConvolution g (initialCorrection p q a b y u) n ^ 2 := by
  have hh := summable_abs_square
    (finite_forcing_summable (max p (q - 1)) hg (initial_correction_support p q a b y u))
  exact ⟨hh, fun N => hh.sum_le_tsum _ (fun n _ => sq_nonneg _)⟩

theorem square_sum_perturbation (v h : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, (v n + h n) ^ 2) ≤
      2 * (∑ n ∈ Finset.range N, v n ^ 2) + 2 * (∑ n ∈ Finset.range N, h n ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  nlinarith [sq_nonneg (v n - h n)]

theorem convolution_power_series (g H : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk H * PowerSeries.mk g) = causalConvolution g H n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, causalConvolution, Nat.succ_eq_add_one, mul_comm]

theorem inverse_forcing_power_series (B : PowerSeries ℝ) (hB : PowerSeries.constantCoeff B ≠ 0)
    (H : ℕ → ℝ) :
    B * PowerSeries.mk (causalConvolution (fun n => PowerSeries.coeff n B⁻¹) H) = PowerSeries.mk H := by
  have heq : PowerSeries.mk (causalConvolution (fun n => PowerSeries.coeff n B⁻¹) H) =
      PowerSeries.mk H * B⁻¹ := by
    ext n
    rw [PowerSeries.coeff_mk]
    have h := convolution_power_series (fun n => PowerSeries.coeff n B⁻¹) H n
    have hmk : PowerSeries.mk (fun n => PowerSeries.coeff n B⁻¹) = B⁻¹ := by
      ext k
      exact PowerSeries.coeff_mk _ _
    simpa only [hmk] using h.symm
  rw [heq, mul_left_comm B, B.mul_inv_cancel hB, mul_one]

theorem inverse_forcing_unique (B U F : PowerSeries ℝ)
    (hB : PowerSeries.constantCoeff B ≠ 0) (h : B * U = F) : U = B⁻¹ * F := by
  calc
    U = 1 * U := by rw [one_mul]
    _ = (B⁻¹ * B) * U := by rw [B.inv_mul_cancel hB]
    _ = B⁻¹ * F := by rw [mul_assoc, h]

theorem inverse_history_energy (p q : ℕ) (a b : ℕ → ℝ)
    (y u : ℤ → ℝ) (B : PowerSeries ℝ) (hB : PowerSeries.constantCoeff B ≠ 0)
    (hg : Summable (fun n => |PowerSeries.coeff n B⁻¹|)) :
    let H := initialCorrection p q a b y u
    let h := causalConvolution (fun n => PowerSeries.coeff n B⁻¹) H
    B * PowerSeries.mk h = PowerSeries.mk H ∧ Summable (fun n => h n ^ 2) := by
  exact ⟨inverse_forcing_power_series B hB _,
    (finite_history_transient_energy p q a b _ y u hg).1⟩

theorem square_summable_bigO_one {h : ℕ → ℝ} (hh : Summable (fun n => h n ^ 2))
    (l : Filter ℕ) : (fun n => h n ^ 2) =O[l] (fun _ => (1 : ℝ)) := by
  apply IsBigO.of_bound (∑' n, h n ^ 2)
  exact Filter.Eventually.of_forall fun n => by
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_one, mul_one]
    exact hh.le_tsum n (fun k _ => sq_nonneg _)

theorem square_prefix_bigO_one {h : ℕ → ℝ} (hh : Summable (fun n => h n ^ 2))
    (l : Filter ℕ) : (fun N => ∑ n ∈ Finset.range N, h n ^ 2) =O[l] (fun _ => (1 : ℝ)) := by
  apply IsBigO.of_bound (∑' n, h n ^ 2)
  exact Filter.Eventually.of_forall fun N => by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), norm_one, mul_one]
    exact hh.sum_le_tsum _ (fun n _ => sq_nonneg _)

theorem square_transient_rate (v h d : ℕ → ℝ) (l : Filter ℕ)
    (hv : (fun n => v n ^ 2) =O[l] d) (hh : Summable (fun n => h n ^ 2))
    (hd : ∀ᶠ n in l, 1 ≤ d n) : (fun n => (v n + h n) ^ 2) =O[l] d := by
  have hunit : (fun _ : ℕ => (1 : ℝ)) =O[l] d := by
    apply IsBigO.of_bound 1
    filter_upwards [hd] with n hn
    simpa only [norm_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ d n)] using hn
  have hdom : (fun n => (v n + h n) ^ 2) =O[l] (fun n => 2 * (v n ^ 2 + h n ^ 2)) := by
    apply isBigO_of_le
    intro n
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (v n - h n)]
  exact hdom.trans ((hv.add ((square_summable_bigO_one hh l).trans hunit)).const_mul_left 2)

theorem square_prefix_transient_rate (v h d : ℕ → ℝ) (l : Filter ℕ)
    (hv : (fun N => ∑ n ∈ Finset.range N, v n ^ 2) =O[l] d)
    (hh : Summable (fun n => h n ^ 2)) (hd : ∀ᶠ n in l, 1 ≤ d n) :
    (fun N => ∑ n ∈ Finset.range N, (v n + h n) ^ 2) =O[l] d := by
  have hunit : (fun _ : ℕ => (1 : ℝ)) =O[l] d := by
    apply IsBigO.of_bound 1
    filter_upwards [hd] with n hn
    simpa only [norm_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ d n)] using hn
  have hdom : (fun N => ∑ n ∈ Finset.range N, (v n + h n) ^ 2) =O[l]
      (fun N => 2 * ((∑ n ∈ Finset.range N, v n ^ 2) + ∑ n ∈ Finset.range N, h n ^ 2)) := by
    apply isBigO_of_le
    intro N
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.norm_of_nonneg (by positivity)]
    simpa only [mul_add] using square_sum_perturbation v h N
  exact hdom.trans ((hv.add ((square_prefix_bigO_one hh l).trans hunit)).const_mul_left 2)

end Paper002
