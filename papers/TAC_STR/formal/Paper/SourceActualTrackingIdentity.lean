import Paper.SourcePredictableTracking
import LegacyPaper002.GenuineNoise
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter Paper002 Paper002.Moment
open scoped ProbabilityTheory ENNReal

-- main.tex:174-177. The nonnegative conditional expectation is used because the finite predictable residual need not be globally square-integrable.
theorem source_original_adapted_and_tracking_identity {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s_init : Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ)
    (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j)) (σ : ℝ)
    (hmean : ∀j,μ[w j|Paper002.fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2)) :
    (∀n,Measurable[Paper002.fullReferenceFiltration r w hr hw n]
      (fun ω=>Paper002.closedTrajectory p q truth s_init (fun j=>r j ω) (fun j=>w j ω) n)) ∧
    (∀n,Measurable[Paper002.fullReferenceFiltration r w hr hw n]
      (fun ω=>Paper002.closedResidual p q truth s_init (fun j=>r j ω) (fun j=>w j ω) n)) ∧
    ∀n,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw n) μ
      (fun ω=>ENNReal.ofReal (((Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) (n+1)).2.1 0-r n ω)^2))=ᵐ[μ]
      (fun ω=>ENNReal.ofReal ((Paper002.closedResidual p q truth s_init (fun j=>r j ω) (fun j=>w j ω) n)^2+σ^2)) := by
  have hφ:=Paper002.closed_phi_adapted p q truth s_init r w hr hw
  have hε:=Paper002.closed_residual_adapted p q truth s_init r w hr hw
  refine ⟨hφ,hε,?_⟩
  intro n
  let F:=Paper002.fullReferenceFiltration r w hr hw
  have hi:=Paper002.Moment.GenuineNoise.genuine_variance_integrable μ F (w n) (hw n) n σ (hvar n)
  have hv:=positive_constant_to_condExp (F n) μ (F.le n) (fun ω=>w n ω^2) ((hw n).pow_const 2)
    hi.2 (ae_of_all μ fun _=>sq_nonneg _) (σ^2) (sq_nonneg σ) (hvar n)
  have hp:=finite_predictable_square_shift (F n) μ (F.le n)
    (fun ω=>Paper002.closedResidual p q truth s_init (fun j=>r j ω) (fun j=>w j ω) n)
    (w n) (hε n) (hw n) hi.1 hi.2 (σ^2) (hmean n) hv
  have he (ω : Ω) : (Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) (n+1)).2.1 0-r n ω=
      Paper002.closedResidual p q truth s_init (fun j=>r j ω) (fun j=>w j ω) n+w n ω:=by
    rw [Paper002.closed_output_equation,Paper002.closedResidual]
    ring
  simpa only [he] using hp

end GramCov.GlobalActual
