import Paper.SourceAtomlessDefined
import Paper.SourceActualTrackingIdentity
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option Elab.async false
namespace GramCov.Defined
open MeasureTheory ProbabilityTheory Filter Paper002 Paper002.Moment
open scoped ProbabilityTheory ENNReal

theorem source_defined_adapted_complete {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s_init : Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ)
    (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j)) (σ : ℝ)
    (hmean : ∀j,μ[w j|Paper002.fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2)) :
    let F:=Paper002.fullReferenceFiltration r w hr hw
    let Defined : Set Ω:={ω | ∀n : ℕ,Paper002.closedGain p q
      (Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) n)≠0}
    MeasurableSet Defined ∧
    (Paper002.closedGain p q s_init≠0→
      (∀j,∀ᵐω∂μ,NoAtoms (@sourceConditionalLaw Ω mΩ μ inferInstance (F j) (w j) ω))→
      (∀ᵐω∂μ,ω∈Defined) ∧ μ Defined=1) ∧
    (∀n,Measurable[F n]
      (fun ω=>Paper002.closedTrajectory p q truth s_init (fun j=>r j ω) (fun j=>w j ω) n)) ∧
    (∀n,Measurable[F n]
      (fun ω=>Paper002.closedResidual p q truth s_init (fun j=>r j ω) (fun j=>w j ω) n)) ∧
    ∀n,positiveConditionalMoment (F n) μ
      (fun ω=>ENNReal.ofReal (((Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) (n+1)).2.1 0-r n ω)^2))=ᵐ[μ]
      (fun ω=>ENNReal.ofReal ((Paper002.closedResidual p q truth s_init (fun j=>r j ω) (fun j=>w j ω) n)^2+σ^2)) := by
  let F:=Paper002.fullReferenceFiltration r w hr hw
  let Defined : Set Ω:={ω | ∀n : ℕ,Paper002.closedGain p q
    (Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) n)≠0}
  have hDefined : MeasurableSet Defined:=by
    simp only [Defined,Set.setOf_forall]
    apply MeasurableSet.iInter
    intro n
    have hstate:=(Paper002.closed_run_adapted p q truth s_init r w hr hw n).mono (F.le n) le_rfl
    exact (measurableSet_eq_fun ((measurable_pi_apply (Fin.natAdd p 0)).comp hstate.fst.fst) measurable_const).compl
  refine ⟨hDefined,?_,GramCov.GlobalActual.source_original_adapted_and_tracking_identity μ p q truth s_init r w hr hw σ hmean hvar⟩
  intro hg0 hatom
  have hp:=source_atomless_gain_defined μ F p q truth (fun _=>s_init) measurable_const
    (ae_of_all μ (fun _=>hg0)) r w
    (fun j=>Paper002.full_reference_measurable r w hr hw j 0)
    (fun j=>Paper002.full_reference_innovation_measurable r w hr hw j) hatom
  exact ⟨hp,(mem_ae_iff_prob_eq_one hDefined).mp hp⟩
end GramCov.Defined
