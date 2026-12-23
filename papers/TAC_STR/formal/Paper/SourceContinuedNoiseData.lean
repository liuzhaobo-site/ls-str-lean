import Paper.SourceCanonicalBurstRecovery
import LegacyPaper002.GenuineNoise
set_option autoImplicit false
set_option maxHeartbeats 6000000
open MeasureTheory ProbabilityTheory Paper002 Paper002.Moment Paper002.Moment.GenuineNoise
open scoped ENNReal ProbabilityTheory
namespace GramCov.GlobalActual
attribute [local instance] sign_path_probability

theorem source_continued_noise_data_from_original_variance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (w : ℕ→Ω→ℝ) (hw : ∀n,Measurable[F (n+1)] (w n))
    (σ s : ℝ) (hσ : 0<σ^2)
    (hmean : ∀n,μ[w n|F n]=ᵐ[μ]fun _=>0)
    (hvar : ∀n,positiveConditionalMoment (F n) μ (fun ω=>ENNReal.ofReal (w n ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (M b : ℕ) :
    let ρ:=μ.prod (signPathMeasure σ)
    let H:=productFiltration F signFiltration
    let v:=continuedNoise μ F w s M (ENNReal.ofReal (b:ℝ))
    (∀n,Measurable[H (n+1)] (v n)) ∧
    (∀n,ρ[v n|H n]=ᵐ[ρ]fun _=>0) ∧
    (∀n,ρ[(fun z=>v n z^2)|H n]=ᵐ[ρ]fun _=>σ^2) ∧
    (∀n,M≤n→positiveConditionalMoment (H n) ρ (fun z=>ENNReal.ofReal (|v n z|^s))≤ᵐ[ρ]
      fun _=>ENNReal.ofReal (max (b:ℝ) (|σ|^s))) ∧
    (∀ω∈momentLocalization μ F w s b,∀ξ : ℕ→ℝ,(fun n=>v n (ω,ξ))=(fun n=>w n ω)) := by
  dsimp only
  letI : IsProbabilityMeasure (signPathMeasure σ):=sign_path_probability σ
  have hwm (n : ℕ) : Measurable (w n):=(hw n).mono (F.le (n+1)) le_rfl
  have hi (n : ℕ):=genuine_variance_integrable μ F (w n) (hwm n) n σ (hvar n)
  have hv (n : ℕ) : μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>σ^2:=
    positive_constant_to_condExp (F n) μ (F.le n) _ ((hwm n).pow_const 2) (hi n).2
      (ae_of_all μ (fun _=>sq_nonneg _)) (σ^2) (sq_nonneg _) (hvar n)
  have hrep:=continued_noise_moments μ F w hwm (fun n=>(hi n).1) (fun n=>(hi n).2) σ s hmean hv M (ENNReal.ofReal (b:ℝ))
  refine ⟨fun n=>continued_noise_adapted μ F w hw s M (ENNReal.ofReal (b:ℝ)) n,hrep.1,hrep.2.1,?_,?_⟩
  · intro n hn
    simpa only [ENNReal.ofReal_max] using hrep.2.2 n hn
  · intro ω hω ξ
    exact Paper002.Moment.BurstWindow.continued_noise_equal_on_localization μ F w s M b ω hω ξ

end GramCov.GlobalActual
