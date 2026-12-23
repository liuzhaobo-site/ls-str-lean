import Paper.MartingaleLinear
import Paper.BlockLower
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.PredictableClock

theorem clock_power_step (x u p : ℝ) (hx : 0 < x) (hu : 0 ≤ u) (hp : 1 < p) :
    u * (x + u) ^ (-p) ≤ (x ^ (1 - p) - (x + u) ^ (1 - p)) / (p - 1) := by
  have hxy : x ≤ x + u := le_add_of_nonneg_right hu
  have hz : (0 : ℝ) ∉ Set.uIcc x (x + u) := by
    rw [Set.uIcc_of_le hxy]
    intro h
    linarith [h.1]
  have hi := intervalIntegral.intervalIntegrable_rpow (μ := volume) (r := -p) (Or.inr hz)
  have hm := intervalIntegral.integral_mono_on (μ := volume) hxy intervalIntegrable_const hi
    (fun t ht => Real.rpow_le_rpow_of_nonpos (hx.trans_le ht.1) ht.2 (by linarith : -p ≤ 0))
  rw [intervalIntegral.integral_const] at hm
  have he := integral_rpow (a := x) (b := x + u) (r := -p)
    (Or.inr ⟨by linarith, hz⟩)
  rw [he] at hm
  have hid : ((x + u) ^ (-p + 1) - x ^ (-p + 1)) / (-p + 1) =
      (x ^ (1 - p) - (x + u) ^ (1 - p)) / (p - 1) := by
    rw [show -p + 1 = 1 - p by ring]
    have hden : (1 - p)⁻¹ = -(p - 1)⁻¹ := by
      rw [show 1 - p = -(p - 1) by ring, inv_neg]
    simp only [div_eq_mul_inv, hden]
    ring
  rw [hid] at hm
  simpa only [add_sub_cancel_left, smul_eq_mul] using hm

noncomputable def clock (u : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, u j

theorem clock_nonnegative (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (n : ℕ) : 0 ≤ clock u n :=
  Finset.sum_nonneg fun j _ => hu j

theorem clock_succ (u : ℕ → ℝ) (n : ℕ) : clock u (n + 1) = clock u n + u n := by
  simp only [clock, Finset.sum_range_succ]

theorem predictable_clock_power_telescope (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (a p : ℝ) (ha : 0 < a) (hp : 1 < p) (n : ℕ) :
    (∑ j ∈ Finset.range n, u j * (a + clock u (j + 1)) ^ (-p)) ≤
      (a ^ (1 - p) - (a + clock u n) ^ (1 - p)) / (p - 1) := by
  induction n with
  | zero => simp [clock]
  | succ n ih =>
    have hx : 0 < a + clock u n := add_pos_of_pos_of_nonneg ha (clock_nonnegative u hu n)
    have hs := clock_power_step (a + clock u n) (u n) p hx (hu n) hp
    rw [Finset.sum_range_succ, clock_succ]
    have he : a + (clock u n + u n) = (a + clock u n) + u n := by ring
    rw [he]
    have h := add_le_add ih hs
    convert h using 1 <;> ring

theorem predictable_clock_power_budget (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (a p : ℝ) (ha : 0 < a) (hp : 1 < p) (n : ℕ) :
    (∑ j ∈ Finset.range n, u j * (a + clock u (j + 1)) ^ (-p)) ≤ a ^ (1 - p) / (p - 1) := by
  have ht := predictable_clock_power_telescope u hu a p ha hp n
  apply ht.trans
  have hnon : 0 ≤ (a + clock u n) ^ (1 - p) := Real.rpow_nonneg (by linarith [clock_nonnegative u hu n]) _
  exact div_le_div_of_nonneg_right (by linarith) (by linarith : 0 ≤ p - 1)

theorem clock_abel_identity (u S : ℕ → ℝ) (a : ℝ) (hzero : S 0 = 0) (n : ℕ) :
    (∑ j ∈ Finset.range n, (a + clock u (j + 1)) * (S (j + 1) - S j)) =
      (a + clock u n) * S n - ∑ j ∈ Finset.range n, u j * S j := by
  induction n with
  | zero => simp [clock, hzero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, clock_succ]
    ring

theorem clock_abel_bound (u S : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (a B : ℝ) (ha : 0 ≤ a)
    (hzero : S 0 = 0) (n : ℕ) (hbound : ∀ j, j ≤ n → |S j| ≤ B) :
    |∑ j ∈ Finset.range n, (a + clock u (j + 1)) * (S (j + 1) - S j)| ≤
      2 * (a + clock u n) * B := by
  have hB : 0 ≤ B := (abs_nonneg (S 0)).trans (hbound 0 (Nat.zero_le n))
  have hQ : 0 ≤ clock u n := clock_nonnegative u hu n
  rw [clock_abel_identity u S a hzero n]
  calc
    _ ≤ |(a + clock u n) * S n| + |∑ j ∈ Finset.range n, u j * S j| := abs_sub _ _
    _ ≤ (a + clock u n) * B + clock u n * B := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + clock u n)]
        exact mul_le_mul_of_nonneg_left (hbound n le_rfl) (by linarith)
      · apply (Finset.abs_sum_le_sum_abs _ _).trans
        calc
          _ = ∑ j ∈ Finset.range n, u j * |S j| := by
            apply Finset.sum_congr rfl
            intro j _
            rw [abs_mul, abs_of_nonneg (hu j)]
          _ ≤ ∑ j ∈ Finset.range n, u j * B := Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hbound j (Finset.mem_range.mp hj).le) (hu j)
          _ = clock u n * B := by rw [← Finset.sum_mul]; rfl
    _ ≤ _ := by nlinarith [mul_nonneg ha hB]

theorem normalized_clock_prefix_bound (u D : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (a B : ℝ) (ha : 0 < a) (n : ℕ)
    (hbound : ∀ k, k ≤ n → |∑ j ∈ Finset.range k, D j / (a + clock u (j + 1))| ≤ B) :
    |∑ j ∈ Finset.range n, D j| ≤ 2 * (a + clock u n) * B := by
  let S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, D j / (a + clock u (j + 1))
  have hinc (j : ℕ) : S (j + 1) - S j = D j / (a + clock u (j + 1)) := by
    simp only [S, Finset.sum_range_succ, add_sub_cancel_left]
  have hb := clock_abel_bound u S hu a B ha.le (by simp [S]) n hbound
  have he : (∑ j ∈ Finset.range n, (a + clock u (j + 1)) * (S (j + 1) - S j)) =
      ∑ j ∈ Finset.range n, D j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hinc j, mul_div_cancel₀ _ (by linarith [clock_nonnegative u hu (j + 1)] : a + clock u (j + 1) ≠ 0)]
  rwa [he] at hb

theorem initial_moment_sum_budget {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (Y V : ℕ → Ω → ℝ≥0∞) (hY : ∀ j, Measurable (Y j))
    (hV : ∀ j, Measurable[F j] (V j)) (K : ℝ≥0∞)
    (hce : ∀ j, positiveConditionalMoment (F j) μ (Y j) ≤ᵐ[μ] V j)
    (hbudget : ∀ N ω, ∑ j ∈ Finset.range N, V j ω ≤ K) (N : ℕ) :
    (fun ω => ∑ j ∈ Finset.range N, positiveConditionalMoment (F 0) μ (Y j) ω) ≤ᵐ[μ]
      fun _ => K := by
  have hbound : positiveConditionalMoment (F 0) μ (fun ω => ∑ j ∈ Finset.range N, Y j ω)
      ≤ᵐ[μ] fun _ => K := by
    apply positive_moment_le_of_integrals (F 0) μ (F.le 0) _ _
      (Finset.measurable_sum _ fun j _ => hY j) measurable_const
    intro S hS
    calc
      _ = ∑ j ∈ Finset.range N, ∫⁻ ω in S, Y j ω ∂μ := lintegral_finset_sum _ fun j _ => hY j
      _ = ∑ j ∈ Finset.range N, ∫⁻ ω in S, positiveConditionalMoment (F j) μ (Y j) ω ∂μ := by
        apply Finset.sum_congr rfl
        intro j _
        exact (positive_moment_set_integral (F j) μ (F.le j) (Y j) (hY j) S
          (F.mono (Nat.zero_le j) _ hS)).symm
      _ ≤ ∑ j ∈ Finset.range N, ∫⁻ ω in S, V j ω ∂μ :=
        Finset.sum_le_sum fun j _ => lintegral_mono_ae (ae_restrict_of_ae (hce j))
      _ = ∫⁻ ω in S, ∑ j ∈ Finset.range N, V j ω ∂μ :=
        (lintegral_finset_sum _ fun j _ => (hV j).mono (F.le j) le_rfl).symm
      _ ≤ _ := lintegral_mono fun ω => hbudget N ω
  have he := positive_moment_finset_sum (Finset.range N) (F 0) μ (F.le 0) Y hY
  filter_upwards [he, hbound] with ω he hb
  rw [he] at hb
  exact hb

end GramCov.PredictableClock
