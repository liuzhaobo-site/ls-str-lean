import Paper.MatrixMaxRandom
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory
namespace GramCov.FirCooling

theorem conditional_initial_budget_tail {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable X) (a : Ω → ℝ) (ha : Measurable[m] a)
    (ha0 : ∀ ω,0<a ω) (B : Ω→ℝ) (hB : ∀ω,0≤B ω)
    (hbound : Paper002.positiveConditionalMoment m μ X≤ᵐ[μ] fun ω => ENNReal.ofReal (B ω))
    (E : Set Ω) (hE : MeasurableSet E) (hsub : ∀ ω,ω∈E → ENNReal.ofReal (a ω)≤X ω) :
    μ[E.indicator (fun _ => (1:ℝ)) | m]≤ᵐ[μ] fun ω => B ω/a ω := by
  classical
  let W : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal ((a ω)⁻¹)
  let Y : Ω → ℝ≥0∞ := fun ω => W ω*X ω
  have hW : Measurable[m] W := ha.inv.ennreal_ofReal
  have hY : Measurable Y := (hW.mono hm le_rfl).mul hX
  let T := Y ⁻¹' Set.Ici (1:ℝ≥0∞)
  have hT : MeasurableSet T := hY measurableSet_Ici
  have hET : E⊆T := by
    intro ω hω
    have h := mul_le_mul_left' (hsub ω hω) (W ω)
    have he : W ω*ENNReal.ofReal (a ω)=1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (ha0 ω).le),inv_mul_cancel₀ (ha0 ω).ne',ENNReal.ofReal_one]
    rw [he] at h
    exact h
  have hind : E.indicator (fun _ => (1:ℝ))≤T.indicator (fun _ => (1:ℝ)) := by
    intro ω
    by_cases hω : ω∈E
    · rw [Set.indicator_of_mem hω,Set.indicator_of_mem (hET hω)]
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hmono := condExp_mono (μ := μ) (m := m)
    ((integrable_const (1:ℝ)).indicator hE) ((integrable_const (1:ℝ)).indicator hT) (ae_of_all μ hind)
  have htail := Paper002.positive_law_tail m μ hm Y hY (1:ℝ≥0∞)
  have hpull := Paper002.Moment.positive_moment_pullout m μ hm X W hX hW
  filter_upwards [hmono,htail,hpull,hbound] with ω hmono htail hpull hbound
  have hmoment : Paper002.positiveConditionalMoment m μ Y ω≤ENNReal.ofReal (B ω/a ω) := by
    rw [hpull]
    apply (mul_le_mul_left' hbound (W ω)).trans_eq
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (ha0 ω).le)]
    congr 1
    ring
  apply hmono.trans
  rw [← htail]
  have h := Paper002.positive_conditional_markov m μ Y ω 1 (B ω/a ω) zero_lt_one
    (div_nonneg (hB ω) (ha0 ω).le) hmoment
  simpa only [ENNReal.ofReal_one,div_one] using h

end GramCov.FirCooling
