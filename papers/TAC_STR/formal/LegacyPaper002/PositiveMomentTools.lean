import LegacyPaper002.NoiseReplacement
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory
namespace Paper002.Moment
variable {Ω : Type*}

theorem positive_weighted_integral (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X W : Ω → ℝ≥0∞) (hX : Measurable X) (hW : Measurable[m] W) :
    (∫⁻ ω, W ω * positiveConditionalMoment m μ X ω ∂μ) = ∫⁻ ω, W ω * X ω ∂μ := by
  have hP := positive_moment_measurable m μ X
  have he : (μ.withDensity (positiveConditionalMoment m μ X)).trim hm =
      (μ.withDensity X).trim hm := by
    apply @Measure.ext Ω m
    intro S hS
    rw [trim_measurableSet_eq hm hS, trim_measurableSet_eq hm hS,
      withDensity_apply _ (hm _ hS), withDensity_apply _ (hm _ hS)]
    exact positive_moment_set_integral m μ hm X hX S hS
  have hw : (∫⁻ ω, W ω ∂μ.withDensity (positiveConditionalMoment m μ X)) =
      ∫⁻ ω, W ω ∂μ.withDensity X := by
    calc
      _ = ∫⁻ ω, W ω ∂(μ.withDensity (positiveConditionalMoment m μ X)).trim hm :=
        (lintegral_trim hm hW).symm
      _ = ∫⁻ ω, W ω ∂(μ.withDensity X).trim hm := by rw [he]
      _ = _ := lintegral_trim hm hW
  rw [lintegral_withDensity_eq_lintegral_mul _ (hP.mono hm le_rfl) (hW.mono hm le_rfl),
    lintegral_withDensity_eq_lintegral_mul _ hX (hW.mono hm le_rfl)] at hw
  simpa only [mul_comm] using hw

theorem positive_moment_pullout (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X W : Ω → ℝ≥0∞) (hX : Measurable X) (hW : Measurable[m] W) :
    positiveConditionalMoment m μ (fun ω => W ω * X ω) =ᵐ[μ]
      fun ω => W ω * positiveConditionalMoment m μ X ω := by
  apply positive_moment_unique m μ hm _ _ ((hW.mono hm le_rfl).mul hX)
    (hW.mul (positive_moment_measurable m μ X))
  intro S hS
  have h := positive_weighted_integral m μ hm X (S.indicator W) hX (hW.indicator hS)
  have he (Y : Ω → ℝ≥0∞) : (fun ω => S.indicator W ω * Y ω) =
      S.indicator (fun ω => W ω * Y ω) := by
    funext ω
    by_cases hs : ω ∈ S <;> simp [hs]
  rw [he, he, lintegral_indicator (hm _ hS), lintegral_indicator (hm _ hS)] at h
  exact h

theorem positive_moment_restrict (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable X) (S : Set Ω) (hS : MeasurableSet[m] S) :
    positiveConditionalMoment m (μ.restrict S) X =ᵐ[μ.restrict S]
      positiveConditionalMoment m μ X := by
  apply positive_moment_unique m (μ.restrict S) hm X _ hX (positive_moment_measurable m μ X)
  intro A hA
  rw [Measure.restrict_restrict (hm _ hA)]
  exact positive_moment_set_integral m μ hm X hX (A ∩ S) (hA.inter hS)

theorem positive_moment_le_of_integrals (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X C : Ω → ℝ≥0∞) (hX : Measurable X) (hC : Measurable[m] C)
    (hbound : ∀ S, MeasurableSet[m] S → (∫⁻ ω in S, X ω ∂μ) ≤ ∫⁻ ω in S, C ω ∂μ) :
    positiveConditionalMoment m μ X ≤ᵐ[μ] C := by
  apply ae_of_ae_trim (hm := hm)
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (m0 := m) (μ := μ.trim hm)
    (positive_moment_measurable m μ X)
  intro S hS _
  rw [← lintegral_indicator hS, ← lintegral_indicator hS,
    lintegral_trim hm ((positive_moment_measurable m μ X).indicator hS), lintegral_trim hm (hC.indicator hS),
    lintegral_indicator (hm _ hS), lintegral_indicator (hm _ hS),
    positive_moment_set_integral m μ hm X hX S hS]
  exact hbound S hS

end Paper002.Moment
