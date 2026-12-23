import LegacyPaper002.GuoGlobal
import LegacyPaper002.NoiseReplacement
import Paper.NoiseSquareLaw

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder BigOperators
namespace Paper002.Moment.GenuineNoise
universe u

theorem genuine_variance_integrable {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w : Ω → ℝ)
    (hw : Measurable w) (n : ℕ) (σ : ℝ)
    (hvar : positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2)) : Integrable w μ ∧ Integrable (fun ω => w ω^2) μ := by
  have hX : Measurable (fun ω => ENNReal.ofReal (w ω^2)) := (hw.pow_const 2).ennreal_ofReal
  have hc := positive_moment_set_integral (F n) μ (F.le n) _ hX Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at hc
  have heq := hc.symm.trans (lintegral_congr_ae hvar)
  apply finite_square_integral_integrable μ w hw
  rw [heq,lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)

theorem genuine_noise_square_strong_law {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀ n,Measurable[F (n+1)] (w n)) (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ,Tendsto (fun N => (∑ j ∈ Finset.range N,w j ω^2)/(N:ℝ)) atTop (𝓝 (σ^2)) := by
  have hwg (n : ℕ) : Measurable (w n) := (hw n).mono (F.le (n+1)) le_rfl
  let c := fun n => positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν))
  have hc : ∀ n,Measurable[F n] (c n) := fun n => positive_moment_measurable _ _ _
  have hv : ∀ n,μ[(fun ω => w n ω^2)|F n]=ᵐ[μ] fun _ => σ^2 := by
    intro n
    have hi := genuine_variance_integrable μ F (w n) (hwg n) n σ (hvar n)
    exact positive_constant_to_condExp (F n) μ (F.le n) (fun ω => w n ω^2)
      ((hwg n).pow_const 2) hi.2 (ae_of_all μ fun _ => sq_nonneg _) (σ^2) (sq_nonneg _) (hvar n)
  have hconditional : ∀ n S,MeasurableSet[F n] S →
      (∫⁻ ω in S,ENNReal.ofReal (|w n ω|^ν) ∂μ)≤∫⁻ ω in S,c n ω ∂μ := by
    intro n S hS
    exact (positive_moment_set_integral (F n) μ (F.le n) _
      (((continuous_abs.measurable.comp (hwg n)).pow_const ν).ennreal_ofReal) S hS).symm.le
  exact GramCov.NoiseSquare.noise_square_strong_law F w (σ^2) ν hσ hν hw hv c hc hconditional hhigh

end Paper002.Moment.GenuineNoise
