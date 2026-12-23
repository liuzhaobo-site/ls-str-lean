import Paper.BlockMoment

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.AuxiliaryScore

theorem initial_selection_positive_bound {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (X : ℕ → Ω → ℝ≥0∞) (hX : ∀ n,Measurable (X n))
    (N : Ω → ℕ) (hN : Measurable[m] N) (C : Ω → ℝ≥0∞)
    (hb : ∀ n,positiveConditionalMoment m μ (X n)≤ᵐ[μ] C) :
    positiveConditionalMoment m μ (fun ω => X (N ω) ω)≤ᵐ[μ] C := by
  classical
  let Y := fun ω => X (N ω) ω
  have hY : Measurable Y := measurable_natural_selection X hX N (hN.mono hm le_rfl)
  have hlocal (n : ℕ) : ∀ᵐ ω ∂μ,N ω=n → positiveConditionalMoment m μ Y ω≤C ω := by
    let W := fun ω => if N ω=n then (1 : ℝ≥0∞) else 0
    have hW : Measurable[m] W := measurable_const.ite (hN (measurableSet_singleton n)) measurable_const
    have hy := positive_moment_pullout m μ hm Y W hY hW
    have hx := positive_moment_pullout m μ hm (X n) W (hX n) hW
    have hid : (fun ω => W ω*Y ω)=(fun ω => W ω*X n ω) := by
      funext ω
      by_cases he : N ω=n
      · simp [W,Y,he]
      · simp [W,he]
    rw [hid] at hy
    filter_upwards [hy,hx,hb n] with ω hy hx hb
    intro hn
    have he := hy.symm.trans hx
    have ht : positiveConditionalMoment m μ Y ω=positiveConditionalMoment m μ (X n) ω := by
      simpa only [W,if_pos hn,one_mul] using he
    exact ht.le.trans hb
  filter_upwards [ae_all_iff.mpr hlocal] with ω he
  exact he (N ω) rfl

theorem initial_selection_conditional_probability {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (E : ℕ → Set Ω) (hE : ∀ n,MeasurableSet (E n))
    (N : Ω → ℕ) (hN : Measurable[m] N) (η : ℝ) (hη : 0≤η)
    (hb : ∀ n, μ[(E n).indicator (fun _ => (1 : ℝ))|m]≤ᵐ[μ] fun _ => η) :
    μ[(fun ω => (E (N ω)).indicator (fun _ => (1 : ℝ)) ω)|m]≤ᵐ[μ] fun _ => η := by
  classical
  let X := fun n => (E n).indicator (fun _ => (1 : ℝ))
  let Y := fun ω => X (N ω) ω
  have hX (n : ℕ) : Measurable (X n) := measurable_const.indicator (hE n)
  have hXi (n : ℕ) : Integrable (X n) μ := (integrable_const 1).indicator (hE n)
  have hX0 (n : ℕ) (ω : Ω) : 0≤X n ω := by
    dsimp only [X]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hY : Measurable Y := measurable_natural_selection X hX N (hN.mono hm le_rfl)
  have hY0 (ω : Ω) : 0≤Y ω := hX0 _ ω
  have hY1 (ω : Ω) : Y ω≤1 := by
    dsimp only [Y,X]
    by_cases he : ω ∈ E (N ω) <;> simp [he]
  have hYi : Integrable Y μ := (integrable_const (1 : ℝ)).mono' hY.aestronglyMeasurable
    (ae_of_all μ fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hY0 ω)]; exact hY1 ω)
  have hp (n : ℕ) : positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (X n ω))≤ᵐ[μ]
      fun _ => ENNReal.ofReal η := by
    have he := positive_moment_ofReal m μ hm (X n) (hX n) (hXi n) (ae_of_all μ (hX0 n))
    filter_upwards [he,hb n] with ω he hb
    exact he.le.trans (ENNReal.ofReal_le_ofReal hb)
  have hpos := initial_selection_positive_bound m μ hm (fun n ω => ENNReal.ofReal (X n ω))
    (fun n => (hX n).ennreal_ofReal) N hN (fun _ => ENNReal.ofReal η) hp
  exact positive_moment_real_bound m hm Y (fun _ => η) hY hY0 hYi (fun _ => hη) hpos

end GramCov.AuxiliaryScore
