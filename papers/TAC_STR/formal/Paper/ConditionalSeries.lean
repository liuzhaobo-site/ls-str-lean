import Paper.ConditionalTrace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false

namespace GramCov
open MeasureTheory Filter
open scoped ProbabilityTheory Topology

theorem summable_integral_norm_series {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (hf : ∀ n, Integrable (f n) μ)
    (hs : Summable (fun n => ∫ ω, ‖f n ω‖ ∂μ)) :
    (∀ᵐ ω ∂μ, Summable (fun n => f n ω)) ∧
    Integrable (fun ω => ∑' n, f n ω) μ := by
  have he : (∑' n, ∫⁻ ω, ‖f n ω‖ₑ ∂μ) ≠ ⊤ := by
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hf _)]
    exact hs.tsum_ofReal_ne_top
  have hm : AEMeasurable (fun ω => ∑' n, ‖f n ω‖ₑ) μ :=
    AEMeasurable.ennreal_tsum (fun n => (hf n).1.enorm)
  have hi : (∫⁻ ω, ∑' n, ‖f n ω‖ₑ ∂μ) ≠ ⊤ := by
    rwa [lintegral_tsum (fun n => (hf n).1.enorm)]
  have ha : ∀ᵐ ω ∂μ, Summable (fun n => f n ω) := by
    filter_upwards [ae_lt_top' hm hi] with ω hω
    have hnorm : Summable (fun n => ‖f n ω‖) := by
      change Summable (fun n => (‖f n ω‖₊ : ℝ))
      rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
      simpa only [coe_nnnorm] using hω.ne
    exact hnorm.of_norm
  refine ⟨ha, ?_, ?_⟩
  · apply aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter ℕ)
      (fun N => (Finset.aestronglyMeasurable_fun_sum (Finset.range N) (fun n _ => (hf n).1)))
    filter_upwards [ha] with ω hω
    exact hω.hasSum.tendsto_sum_nat
  · rw [hasFiniteIntegral_iff_enorm]
    exact lt_of_le_of_lt (lintegral_mono (fun ω => enorm_tsum_le_tsum_enorm))
      (lt_top_iff_ne_top.mpr hi)

theorem conditional_series_commutes {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (f : ℕ → Ω → ℝ) (hf : ∀ n, Integrable (f n) μ)
    (hn : ∀ n, 0 ≤ᵐ[μ] f n)
    (hs : Summable (fun n => ∫ ω, f n ω ∂μ)) :
    Integrable (fun ω => ∑' n, f n ω) μ ∧
    μ[fun ω => ∑' n, f n ω | m] =ᵐ[μ] fun ω => ∑' n, μ[f n | m] ω := by
  have hnf (n : ℕ) : (∫ ω, ‖f n ω‖ ∂μ) = ∫ ω, f n ω ∂μ := by
    apply integral_congr_ae
    filter_upwards [hn n] with ω hω
    exact Real.norm_of_nonneg hω
  have has := summable_integral_norm_series μ f hf (by simpa only [hnf] using hs)
  let g := fun n => μ[f n | m]
  have hg (n : ℕ) : Integrable (g n) μ := integrable_condExp
  have hgn (n : ℕ) : 0 ≤ᵐ[μ] g n := condExp_nonneg (hn n)
  have hgnorm (n : ℕ) : (∫ ω, ‖g n ω‖ ∂μ) = ∫ ω, f n ω ∂μ := by
    calc
      _ = ∫ ω, g n ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [hgn n] with ω hω
        exact Real.norm_of_nonneg hω
      _ = _ := integral_condExp hm
  have hgs := summable_integral_norm_series μ g hg (by simpa only [hgnorm] using hs)
  let fs := fun N ω => ∑ n ∈ Finset.range N, f n ω
  let gs := fun N ω => ∑ n ∈ Finset.range N, g n ω
  have hfsi (N : ℕ) : Integrable (fs N) μ := integrable_finset_sum _ (fun n _ => hf n)
  have hgsi (N : ℕ) : Integrable (gs N) μ := integrable_finset_sum _ (fun n _ => hg n)
  have hfl : ∀ᵐ ω ∂μ, Tendsto (fun N => fs N ω) atTop (𝓝 (∑' n, f n ω)) :=
    has.1.mono (fun ω hω => hω.hasSum.tendsto_sum_nat)
  have hgl : ∀ᵐ ω ∂μ, Tendsto (fun N => gs N ω) atTop (𝓝 (∑' n, g n ω)) :=
    hgs.1.mono (fun ω hω => hω.hasSum.tendsto_sum_nat)
  have hfb (N : ℕ) : ∀ᵐ ω ∂μ, ‖fs N ω‖ ≤ ∑' n, f n ω := by
    filter_upwards [has.1, ae_all_iff.mpr hn] with ω hω hnω
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun n _ => hnω n))]
    exact hω.sum_le_tsum _ (fun n _ => hnω n)
  have hgb (N : ℕ) : ∀ᵐ ω ∂μ, ‖gs N ω‖ ≤ ∑' n, g n ω := by
    filter_upwards [hgs.1, ae_all_iff.mpr hgn] with ω hω hnω
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun n _ => hnω n))]
    exact hω.sum_le_tsum _ (fun n _ => hnω n)
  have he (N : ℕ) : μ[fs N | m] =ᵐ[μ] μ[gs N | m] := by
    have hfs := condExp_finset_sum (μ := μ) (s := Finset.range N) (fun n _ => hf n) m
    have hgs := condExp_finset_sum (μ := μ) (s := Finset.range N) (fun n _ => hg n) m
    have hgg : ∀ᵐ ω ∂μ, ∀ n : ℕ, μ[g n | m] ω = g n ω :=
      ae_all_iff.mpr (fun n => condExp_condExp_of_le le_rfl hm)
    filter_upwards [hfs, hgs, hgg] with ω hfs hgs hgg
    simp only [Finset.sum_apply] at hfs hgs
    have hfe : fs N = ∑ n ∈ Finset.range N, f n := by funext ω; simp only [fs, Finset.sum_apply]
    have hge : gs N = ∑ n ∈ Finset.range N, g n := by funext ω; simp only [gs, Finset.sum_apply]
    rw [hfe, hge, hfs, hgs]
    exact Finset.sum_congr rfl (fun n _ => (hgg n).symm)
  have hce := tendsto_condExp_unique fs gs _ _ hfsi hgsi hfl hgl
    _ has.2 _ hgs.2 hfb hgb he
  have hinit : μ[fun ω => ∑' n, g n ω | m] =ᵐ[μ] fun ω => ∑' n, g n ω := by
    let G := fun ω => (∑' n, ENNReal.ofReal (g n ω)).toReal
    have hG : StronglyMeasurable[m] G := by
      letI : MeasurableSpace Ω := m
      exact (Measurable.ennreal_tsum (fun n =>
        (stronglyMeasurable_condExp (m := m) (μ := μ) (f := f n)).measurable.ennreal_ofReal)).ennreal_toReal.stronglyMeasurable
    have hGe : G =ᵐ[μ] fun ω => ∑' n, g n ω := by
      filter_upwards [hgs.1, ae_all_iff.mpr hgn] with ω hω hnω
      dsimp [G]
      rw [← ENNReal.ofReal_tsum_of_nonneg hnω hω, ENNReal.toReal_ofReal
        (tsum_nonneg hnω)]
    exact condExp_of_aestronglyMeasurable' hm
      (hG.aestronglyMeasurable.congr hGe) hgs.2
  exact ⟨has.2, hce.trans hinit⟩

theorem nonnegative_series_integrals_summable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (b : ℕ → Ω → ℝ) (hb : ∀ n, Integrable (b n) μ)
    (hn : ∀ n, 0 ≤ᵐ[μ] b n) (hs : ∀ᵐ ω ∂μ, Summable (fun n => b n ω))
    (hi : Integrable (fun ω => ∑' n, b n ω) μ) :
    Summable (fun n => ∫ ω, b n ω ∂μ) := by
  apply summable_of_sum_range_le (fun n => integral_nonneg_of_ae (hn n))
  intro N
  rw [← integral_finset_sum _ (fun n _ => hb n)]
  apply integral_mono_ae (integrable_finset_sum _ (fun n _ => hb n)) hi
  filter_upwards [hs, ae_all_iff.mpr hn] with ω hω hnω
  exact hω.sum_le_tsum _ (fun n _ => hnω n)

theorem conditional_series_domination {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (f b : ℕ → Ω → ℝ) (hf : ∀ n, Integrable (f n) μ)
    (hfn : ∀ n, 0 ≤ᵐ[μ] f n) (hb : ∀ n, Integrable (b n) μ)
    (hbn : ∀ n, 0 ≤ᵐ[μ] b n) (hbs : ∀ᵐ ω ∂μ, Summable (fun n => b n ω))
    (hbi : Integrable (fun ω => ∑' n, b n ω) μ)
    (hce : ∀ n, μ[f n | m] ≤ᵐ[μ] b n) :
    Integrable (fun ω => ∑' n, f n ω) μ ∧
    μ[fun ω => ∑' n, f n ω | m] ≤ᵐ[μ] fun ω => ∑' n, b n ω := by
  have hsb := nonnegative_series_integrals_summable μ b hb hbn hbs hbi
  have hsf : Summable (fun n => ∫ ω, f n ω ∂μ) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg_of_ae (hfn n)) _ hsb
    intro n
    rw [← integral_condExp hm]
    exact integral_mono_ae integrable_condExp (hb n) (hce n)
  have h := conditional_series_commutes m μ hm f hf hfn hsf
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2, hbs, ae_all_iff.mpr hce,
      ae_all_iff.mpr (fun n => condExp_nonneg (hfn n))] with ω he hs hle hn
  rw [he]
  have hsg := Summable.of_nonneg_of_le hn hle hs
  exact hsg.tsum_le_tsum hle hs

end GramCov
