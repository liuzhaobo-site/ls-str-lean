import Paper.CrossSeries
import Paper.ConditionalSeries
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
namespace GramCov
open MeasureTheory Filter
open scoped ProbabilityTheory Topology

theorem conditional_cross_series {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (L H D K : ℝ) (hL : 1 ≤ L) (hH : L ≤ H) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (f : ℕ → Ω → ℝ) (hf : ∀ n, Integrable (f n) μ) (hn : ∀ n, 0 ≤ᵐ[μ] f n)
    (hce : ∀ n, μ[f n | m] ≤ᵐ[μ]
      fun _ => K * ((D + Real.log (1 + (n : ℝ) / H)) / (L + n)^2)) :
    Integrable (fun ω => ∑' n, f n ω) μ ∧
    μ[fun ω => ∑' n, f n ω | m] ≤ᵐ[μ] fun _ => 2 * K * (D + 1) / L := by
  let w := fun n : ℕ => (D + Real.log (1 + (n : ℝ) / H)) / (L + n)^2
  have hw := cross_series_bound L H D hL hH hD
  have hHp : 0 < H := lt_of_lt_of_le (by linarith : 0 < L) hH
  have hwn (n : ℕ) : 0 ≤ w n := by
    apply div_nonneg
    · exact add_nonneg hD (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    · positivity
  have h := conditional_series_domination m μ hm f (fun n _ => K * w n) hf hn
    (fun n => integrable_const _) (fun n => Filter.Eventually.of_forall (fun _ => mul_nonneg hK (hwn n)))
    (Filter.Eventually.of_forall (fun _ => hw.1.mul_left K))
    (integrable_const _) hce
  refine ⟨h.1, h.2.trans ?_⟩
  filter_upwards with ω
  rw [tsum_mul_left]
  have hb := mul_le_mul_of_nonneg_left hw.2 hK
  dsimp [w]
  calc
    _ ≤ K * (2 * (D + 1) / L) := hb
    _ = _ := by ring

theorem conditional_stopped_energy_series {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (L H D K κ : ℝ) (hL : 1 ≤ L) (hH : L ≤ H) (hD : 0 ≤ D)
    (hK : 0 ≤ K) (hκ : 0 ≤ κ) (τ : Ω → WithTop ℕ)
    (hτ : ∀ n : ℕ, MeasurableSet {ω | (n : WithTop ℕ) < τ ω})
    (u a : ℕ → Ω → ℝ) (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hun : ∀ n, 0 ≤ᵐ[μ] u n) (ha : ∀ n, Integrable (a n) μ)
    (han : ∀ n, 0 ≤ᵐ[μ] a n) (hce : ∀ n, μ[a n | m] ≤ᵐ[μ] fun _ => κ)
    (hbound : ∀ n : ℕ, ∀ᵐ ω ∂μ, (n : WithTop ℕ) < τ ω →
      u n ω ≤ K * ((D + Real.log (1 + (n : ℝ) / H)) / (L + n)^2) * a n ω) :
    let v := fun n : ℕ => {ω | (n : WithTop ℕ) < τ ω}.indicator (u n)
    Integrable (fun ω => ∑' n, v n ω) μ ∧
    μ[fun ω => ∑' n, v n ω | m] ≤ᵐ[μ] fun _ => 2 * (K * κ) * (D + 1) / L := by
  classical
  dsimp only
  let v := fun n : ℕ => {ω | (n : WithTop ℕ) < τ ω}.indicator (u n)
  let w := fun n : ℕ => K * ((D + Real.log (1 + (n : ℝ) / H)) / (L + n)^2)
  have hHp : 0 < H := lt_of_lt_of_le (by linarith : 0 < L) hH
  have hwn (n : ℕ) : 0 ≤ w n := by
    apply mul_nonneg hK
    apply div_nonneg
    · exact add_nonneg hD (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    · positivity
  have hvn (n : ℕ) : 0 ≤ᵐ[μ] v n := by
    filter_upwards [hun n] with ω hω
    change 0 ≤ u n ω at hω
    by_cases ht : (n : WithTop ℕ) < τ ω
    · simpa [v, ht] using hω
    · simp [v, ht]
  have hdom (n : ℕ) : v n ≤ᵐ[μ] fun ω => w n * a n ω := by
    filter_upwards [hbound n, han n] with ω hb hn
    by_cases ht : (n : WithTop ℕ) < τ ω
    · simpa [v, w, ht] using hb ht
    · simpa [v, ht] using mul_nonneg (hwn n) hn
  have hvi (n : ℕ) : Integrable (v n) μ := by
    apply (ha n).const_mul (w n) |>.mono' ((hu n).indicator (hτ n))
    filter_upwards [hvn n, hdom n] with ω hn hd
    rwa [Real.norm_of_nonneg hn]
  apply conditional_cross_series m μ hm L H D (K * κ) hL hH hD (mul_nonneg hK hκ) v hvi hvn
  intro n
  have hmono := condExp_mono (m := m) (hvi n) ((ha n).const_mul (w n)) (hdom n)
  have hc := condExp_smul (μ := μ) (m := m) (w n) (a n)
  filter_upwards [hmono, hc, hce n] with ω hm hc hb
  change μ[fun ω => w n * a n ω | m] ω = w n * μ[a n | m] ω at hc
  rw [hc] at hm
  have hh := hm.trans (mul_le_mul_of_nonneg_left hb (hwn n))
  convert hh using 1 <;> dsimp [w] <;> ring

theorem cross_series_tendsto_zero {ι : Type*} (l : Filter ι) (L H D : ι → ℝ)
    (hL : Tendsto L l atTop) (hD : Tendsto (fun i => D i / L i) l (𝓝 0))
    (hdom : ∀ᶠ i in l, 1 ≤ L i ∧ L i ≤ H i ∧ 0 ≤ D i) :
    Tendsto (fun i => ∑' n : ℕ, (D i + Real.log (1 + (n : ℝ) / H i)) / (L i + n)^2)
      l (𝓝 0) := by
  have hi : Tendsto (fun i => (D i + 1) / L i) l (𝓝 0) := by
    simpa only [add_div, zero_add] using hD.add (tendsto_const_nhds.div_atTop hL :
      Tendsto (fun i => (1 : ℝ) / L i) l (𝓝 0))
  apply squeeze_zero' _ _ (by simpa using hi.const_mul 2)
  · filter_upwards [hdom] with i hd
    apply tsum_nonneg
    intro n
    have hH : 0 < H i := lt_of_lt_of_le (by linarith : 0 < L i) hd.2.1
    apply div_nonneg
    · exact add_nonneg hd.2.2 (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    · positivity
  · filter_upwards [hdom] with i hd
    simpa only [mul_div_assoc] using (cross_series_bound (L i) (H i) (D i) hd.1 hd.2.1 hd.2.2).2

theorem conditional_random_cross_series {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (L H D : Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hL : ∀ ω, 1 ≤ L ω) (hH : ∀ ω, L ω ≤ H ω) (hD : ∀ ω, 0 ≤ D ω)
    (hLm : StronglyMeasurable[m] L) (hHm : StronglyMeasurable[m] H)
    (hDm : StronglyMeasurable[m] D)
    (hentry : Integrable (fun ω => (D ω + 1) / L ω) μ)
    (f : ℕ → Ω → ℝ) (hf : ∀ n, Integrable (f n) μ) (hn : ∀ n, 0 ≤ᵐ[μ] f n)
    (hce : ∀ n, μ[f n | m] ≤ᵐ[μ]
      fun ω => K * ((D ω + Real.log (1 + (n : ℝ) / H ω)) / (L ω + n)^2)) :
    Integrable (fun ω => ∑' n, f n ω) μ ∧
    μ[fun ω => ∑' n, f n ω | m] ≤ᵐ[μ] fun ω => 2 * K * (D ω + 1) / L ω := by
  let b := fun n : ℕ => fun ω =>
    K * ((D ω + Real.log (1 + (n : ℝ) / H ω)) / (L ω + n)^2)
  have hb (n : ℕ) : StronglyMeasurable[m] (b n) := by
    letI : MeasurableSpace Ω := m
    exact (((hDm.measurable.add ((measurable_const.add
      (measurable_const.div hHm.measurable)).log)).div
      ((hLm.measurable.add measurable_const).pow_const 2)).const_mul K).stronglyMeasurable
  have hbn (n : ℕ) (ω : Ω) : 0 ≤ b n ω := by
    have hHp : 0 < H ω := lt_of_lt_of_le (by linarith [hL ω] : 0 < L ω) (hH ω)
    exact mul_nonneg hK (div_nonneg
      (add_nonneg (hD ω) (Real.log_nonneg (le_add_of_nonneg_right (by positivity))))
      (sq_nonneg _))
  have hbs (ω : Ω) : Summable (fun n => b n ω) :=
    (cross_series_bound (L ω) (H ω) (D ω) (hL ω) (hH ω) (hD ω)).1.mul_left K
  have hbound (ω : Ω) : (∑' n, b n ω) ≤ 2 * K * (D ω + 1) / L ω := by
    rw [show (fun n => b n ω) = fun n : ℕ =>
      K * ((D ω + Real.log (1 + (n : ℝ) / H ω)) / (L ω + n)^2) by rfl, tsum_mul_left]
    have hh := mul_le_mul_of_nonneg_left
      (cross_series_bound (L ω) (H ω) (D ω) (hL ω) (hH ω) (hD ω)).2 hK
    convert hh using 1 <;> ring
  have hsm : AEStronglyMeasurable (fun ω => ∑' n, b n ω) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (fun N => (Finset.stronglyMeasurable_fun_sum (Finset.range N)
        (fun n _ => (hb n).mono hm)).aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun ω => (hbs ω).hasSum.tendsto_sum_nat)
  have hi : Integrable (fun ω => 2 * K * (D ω + 1) / L ω) μ := by
    simpa only [mul_div_assoc] using hentry.const_mul (2 * K)
  have hbi : Integrable (fun ω => ∑' n, b n ω) μ := by
    apply hi.mono' hsm
    filter_upwards with ω
    rw [Real.norm_of_nonneg (tsum_nonneg (fun n => hbn n ω))]
    exact hbound ω
  have hbn' (n : ℕ) : 0 ≤ᵐ[μ] b n := Filter.Eventually.of_forall (hbn n)
  have hbi' (n : ℕ) : Integrable (b n) μ := by
    apply hbi.mono' ((hb n).mono hm).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_of_nonneg (hbn n ω)]
    exact (hbs ω).le_tsum n (fun j _ => hbn j ω)
  have hh := conditional_series_domination m μ hm f b hf hn hbi' hbn'
    (Filter.Eventually.of_forall hbs) hbi hce
  exact ⟨hh.1, hh.2.trans (Filter.Eventually.of_forall hbound)⟩

theorem entry_ratio_integrable_on {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (L D : Ω → ℝ)
    (hL : ∀ ω, 1 ≤ L ω) (hD : ∀ ω, 0 ≤ D ω)
    (hLm : StronglyMeasurable L) (hDm : StronglyMeasurable D)
    (E : Set Ω) (hE : MeasurableSet E) (N : ℝ) (hN : 0 ≤ N)
    (hbounded : ∀ ω ∈ E, D ω ≤ N) :
    Integrable (fun ω => (D ω + 1) / L ω) (μ.restrict E) := by
  apply (integrable_const (N+1)).mono'
    ((hDm.measurable.add_const 1).div hLm.measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hE] with ω hω
  have hLp : 0 < L ω := by linarith [hL ω]
  have hpos : 0 ≤ (D ω + 1) / L ω := div_nonneg (by linarith [hD ω]) hLp.le
  rw [Real.norm_of_nonneg hpos]
  apply (div_le_iff₀ hLp).mpr
  have hb := hbounded ω hω
  nlinarith [mul_nonneg (by linarith : 0 ≤ N+1) (sub_nonneg.mpr (hL ω))]

end GramCov
