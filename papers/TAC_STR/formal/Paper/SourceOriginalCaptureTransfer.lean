import Paper.BurstLocalizedNoise
import Paper.SourceRestartRates
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter Asymptotics Paper002
open scoped ProbabilityTheory ENNReal BigOperators Topology

-- main.tex:350-366. Only original-mu all-restart performance is used. No globally well-defined auxiliary CE recursion assumption is introduced.
theorem source_original_performance_on_continued_capture {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (p q : ℕ) (truth : Paper002.Vec (p+(q+1))) (s_init : Paper002.ClosedState p q)
    (r w : ℕ→Ω→ℝ) (σ s : ℝ) (test : Paper002.Vec (p+(q+1))→Prop)
    (horiginal : ∀ᵐω∂μ,∀N,
      (∀j,test (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) (N+j)).1.1)→
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth
        (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) N)
        (fun j=>r (N+j) ω) (fun j=>w (N+j) ω))=O[atTop] (fun n=>(n:ℝ))) ∧
      ((fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth
        (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) N)
        (fun l=>r (N+l) ω) (fun l=>w (N+l) ω) j)^2)=o[atTop] (fun n=>(n:ℝ)))) :
    ∀ᵐz∂μ.prod (signPathMeasure σ),∀b M N : ℕ,
      z.1∈momentLocalization μ F w s b→
      (∀j,test (Paper002.closedRun p q truth s_init (fun l=>r l z.1)
        (fun l=>continuedNoise μ F w s M (ENNReal.ofReal (b:ℝ)) l z) (N+j)).1.1)→
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s_init (fun j=>r j z.1)
        (fun j=>continuedNoise μ F w s M (ENNReal.ofReal (b:ℝ)) j z))=O[atTop] (fun n=>(n:ℝ))) ∧
      ((fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth s_init (fun l=>r l z.1)
        (fun l=>continuedNoise μ F w s M (ENNReal.ofReal (b:ℝ)) l z) j)^2)=o[atTop] (fun n=>(n:ℝ))) := by
  letI : IsProbabilityMeasure (signPathMeasure σ):=sign_path_probability σ
  have hlift : ∀ᵐz∂μ.prod (signPathMeasure σ),∀N,
      (∀j,test (Paper002.closedRun p q truth s_init (fun l=>r l z.1) (fun l=>w l z.1) (N+j)).1.1)→
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth
        (Paper002.closedRun p q truth s_init (fun l=>r l z.1) (fun l=>w l z.1) N)
        (fun j=>r (N+j) z.1) (fun j=>w (N+j) z.1))=O[atTop] (fun n=>(n:ℝ))) ∧
      ((fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth
        (Paper002.closedRun p q truth s_init (fun l=>r l z.1) (fun l=>w l z.1) N)
        (fun l=>r (N+l) z.1) (fun l=>w (N+l) z.1) j)^2)=o[atTop] (fun n=>(n:ℝ))):=
    (MeasureTheory.measurePreserving_fst (μ:=μ) (ν:=signPathMeasure σ)).quasiMeasurePreserving.ae horiginal
  filter_upwards [hlift] with z hz
  intro b M N hd hcap
  have heq:=Paper002.Moment.BurstWindow.continued_noise_equal_on_localization μ F w s M b z.1 hd z.2
  rw [heq] at hcap ⊢
  have hp:=hz N hcap
  exact source_actual_rates_from_restart p q truth s_init (fun j=>r j z.1) (fun j=>w j z.1) N hp.2 hp.1

end GramCov.GlobalActual
