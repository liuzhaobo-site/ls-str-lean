import Paper.BurstLagJoint
import LegacyPaper002.NoiseReplacement
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory ENNReal BigOperators
namespace Paper002.Moment.BurstWindow
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- latex/main.tex:160-165. The original ν>2 condition supplies every lower positive moment on the very same filtration.
theorem lower_conditional_moment_general (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀ n,Measurable[F (n+1)] (w n)) (s ν : ℝ) (hs : 0≤s) (hsν : s≤ν) :
    ∀ᵐ ω ∂μ,∀ n : ℕ,positiveConditionalMoment (F n) μ (fun x=>ENNReal.ofReal (|w n x|^s)) ω≤
      1+positiveConditionalMoment (F n) μ (fun x=>ENNReal.ofReal (|w n x|^ν)) ω := by
  apply ae_all_iff.mpr
  intro n
  let X:=fun ω=>ENNReal.ofReal (|w n ω|^ν)
  have hwm : Measurable (w n):=(hw n).mono (F.le (n+1)) le_rfl
  have hX : Measurable X:=((continuous_abs.measurable.comp hwm).pow_const ν).ennreal_ofReal
  have hS : Measurable (fun ω=>ENNReal.ofReal (|w n ω|^s)):=
    ((continuous_abs.measurable.comp hwm).pow_const s).ennreal_ofReal
  have hb:=positive_moment_mono (F n) μ (F.le n) _ (fun ω=>(1:ℝ≥0∞)+X ω) hS
    (measurable_const.add hX) (ae_of_all μ (fun ω=>by
      have hh:=ENNReal.ofReal_le_ofReal (lower_power_bound (w n ω) s ν hs hsν)
      simpa only [ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (abs_nonneg _) _),ENNReal.ofReal_one] using hh))
  have ha:=positive_moment_add (F n) μ (F.le n) (fun _=>(1:ℝ≥0∞)) X measurable_const hX
  have hc:=positive_moment_const (F n) μ (F.le n) (1:ℝ≥0∞)
  filter_upwards [hb,ha,hc] with ω hb ha hc
  rw [ha,hc] at hb
  exact hb

theorem lower_conditional_moment_envelope (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀ n,Measurable[F (n+1)] (w n)) (s ν : ℝ) (hs : 0≤s) (hsν : s≤ν)
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x=>ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x=>ENNReal.ofReal (|w n x|^s)) ω≤ENNReal.ofReal K := by
  filter_upwards [lower_conditional_moment_general F w hw s ν hs hsν,hhigh] with ω hl hh
  obtain ⟨K,hK,hb⟩:=hh
  refine ⟨1+K,by linarith,?_⟩
  intro n
  exact (hl n).trans ((add_le_add_left (hb n) 1).trans_eq (by
    rw [ENNReal.ofReal_add zero_le_one hK,ENNReal.ofReal_one]))

end Paper002.Moment.BurstWindow
