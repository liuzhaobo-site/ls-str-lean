import Paper.SourceLocalizedStageProbability
import Paper.SourceDelayedSuccessTransfer
import Paper.SourceRandomStageProbability
import Paper.SourceRestartRates
set_option autoImplicit false
set_option maxHeartbeats 10000000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter Asymptotics Paper002
open scoped ProbabilityTheory ENNReal BigOperators Topology

-- Independent replacement clock M; the conditional selection time and stage times are unchanged. Source main.tex:350-366. The actual terminal state uses the random duration known after the fixed burst window; full original trajectories are recovered internally.
theorem source_delayed_localized_random_stage_failure_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r w : ℕ→Ω→ℝ)
    (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ s : ℝ) (b N N₁ M p q : ℕ) (h₁ : N≤N₁)
    (truth : Paper002.Vec (p+(q+1))) (s_init : Paper002.ClosedState p q)
    (D : Set Ω) (hD : MeasurableSet D)
    (hDmoment : ∀ω∈D,ω∈momentLocalization μ (Paper002.fullReferenceFiltration r w hr hw) w s b)
    (A : Set Ω) (G : Set (Ω×(ℕ→ℝ)))
    (hG : MeasurableSet[(productFiltration (fullReferenceFiltration r w hr hw) signFiltration) N₁] G)
    (T C : ℕ→Set (Ω×(ℕ→ℝ)))
    (hT : ∀j,MeasurableSet[(productFiltration (fullReferenceFiltration r w hr hw) signFiltration) (N₁+j)] (T j))
    (hC : ∀j,MeasurableSet (C j))
    (t : (Ω×(ℕ→ℝ))→ℕ)
    (ht : Measurable[(productFiltration (fullReferenceFiltration r w hr hw) signFiltration) N₁] t)
    (hpG : ∀ᵐz∂μ.prod (signPathMeasure σ),z.1∈A→(17/24:ℝ)≤
      (μ.prod (signPathMeasure σ))[G.indicator (fun _=>(1:ℝ))|
        (productFiltration (fullReferenceFiltration r w hr hw) signFiltration) N] z)
    (hpT : ∀ᵐz∂μ.prod (signPathMeasure σ),z∈G→(3/4:ℝ)≤
      (μ.prod (signPathMeasure σ))[({x|x∈T (t x)}).indicator (fun _=>(1:ℝ))|
        (productFiltration (fullReferenceFiltration r w hr hw) signFiltration) N₁] z)
    (hpC : ∀j,∀ᵐz∂μ.prod (signPathMeasure σ),z∈T j→(1/2:ℝ)≤
      (μ.prod (signPathMeasure σ))[(C j).indicator (fun _=>(1:ℝ))|
        (productFiltration (fullReferenceFiltration r w hr hw) signFiltration) (N₁+j)] z)
    (hperformance : ∀ᵐz∂μ.prod (signPathMeasure σ),z.1∈D→z∈G∩{x|x∈T (t x)∩C (t x)}→
      let wc:=fun j=>continuedNoise μ (fullReferenceFiltration r w hr hw) w s M (ENNReal.ofReal (b:ℝ)) j z
      let rt:=fun j=>r j z.1
      let Nt:=N₁+t z
      let sN:=Paper002.closedRun p q truth s_init rt wc Nt
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth sN
        (fun j=>rt (Nt+j)) (fun j=>wc (Nt+j)))=O[atTop] (fun l=>(l:ℝ))) ∧
      ((fun l=>∑j∈Finset.range l,(Paper002.closedResidual p q truth sN
        (fun k=>rt (Nt+k)) (fun k=>wc (Nt+k)) j)^2)=o[atTop] (fun l=>(l:ℝ)))) :
    ∀ᵐω∂μ,ω∈A→μ[(Paper002.closedFailure p q truth s_init r w∩
      D).indicator
        (fun _=>(1:ℝ))|fullReferenceFiltration r w hr hw N] ω≤3/4 := by
  letI : IsProbabilityMeasure (signPathMeasure σ):=sign_path_probability σ
  let F:=fullReferenceFiltration r w hr hw
  let H:=productFiltration F signFiltration
  let ρ:=μ.prod (signPathMeasure σ)
  have hp:=localized_random_terminal_three_stage_probability (H N) (H N₁) (fun j=>H (N₁+j)) ρ
    (H.mono h₁) (fun j=>H.mono (Nat.le_add_right N₁ j)) (fun j=>H.le (N₁+j))
    (Prod.fst ⁻¹' A) G hG T C hT hC t ht hpG hpT hpC
  have hperformanceGlobal : ∀ᵐz∂ρ,z.1∈D→z∈G∩{x|x∈T (t x)∩C (t x)}→
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s_init (fun j=>r j z.1)
        (fun j=>continuedNoise μ F w s M (ENNReal.ofReal (b:ℝ)) j z)))
        =O[atTop] (fun l=>(l:ℝ)) ∧
      (fun l=>∑j∈Finset.range l,(Paper002.closedResidual p q truth s_init (fun k=>r k z.1)
        (fun k=>continuedNoise μ F w s M (ENNReal.ofReal (b:ℝ)) k z) j)^2)
        =o[atTop] (fun l=>(l:ℝ)):=by
    filter_upwards [hperformance] with z hz
    intro hd hmem
    have hh:=hz hd hmem
    exact source_actual_rates_from_restart p q truth s_init (fun j=>r j z.1)
      (fun j=>continuedNoise μ F w s M (ENNReal.ofReal (b:ℝ)) j z) (N₁+t z) hh.2 hh.1
  have hb:=source_delayed_localized_failure_from_continued_success μ r w hr hw σ s b N M p q (17/64)
    truth s_init D hD hDmoment A _ hp.1 hp.2 hperformanceGlobal
  filter_upwards [hb] with ω hb
  intro ha
  have hh:=hb ha
  linarith

end GramCov.GlobalActual
