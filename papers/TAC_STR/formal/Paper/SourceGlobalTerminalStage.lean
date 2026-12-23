import Paper.SourceGlobalStagePerformance
import Paper.SourceRestartRates
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter Asymptotics Paper002
open scoped ProbabilityTheory ENNReal BigOperators Topology

-- main.tex:350-366: local success after the terminal restart yields the original global conclusion; no global target-rate or disjointness premise is inserted.
theorem source_actual_main_performance_from_terminal_stages {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r w : ℕ→Ω→ℝ)
    (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ s ν : ℝ) (hs : 0≤s) (hsν : s≤ν)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,
      positiveConditionalMoment (fullReferenceFiltration r w hr hw j) μ
        (fun x=>ENNReal.ofReal (|w j x|^ν)) ω≤ENNReal.ofReal K)
    (p q : ℕ) (truth : Paper002.Vec (p+(q+1))) (s_init : Paper002.ClosedState p q)
    (N₁ N₂ : (ℕ×ℕ)→ℕ→ℕ)
    (h₁ : ∀i n,n≤N₁ i n) (h₂ : ∀i n,N₁ i n≤N₂ i n)
    (A : (ℕ×ℕ)→ℕ→Set Ω) (G T C : (ℕ×ℕ)→ℕ→Set (Ω×(ℕ→ℝ)))
    (hG : ∀i n,MeasurableSet[(productFiltration (fullReferenceFiltration r w hr hw) signFiltration) (N₁ i n)] (G i n))
    (hT : ∀i n,MeasurableSet[(productFiltration (fullReferenceFiltration r w hr hw) signFiltration) (N₂ i n)] (T i n))
    (hC : ∀i n,MeasurableSet (C i n))
    (hpG : ∀i n,∀ᵐz∂μ.prod (signPathMeasure σ),z.1∈A i n→(3/4:ℝ)≤
      (μ.prod (signPathMeasure σ))[(G i n).indicator (fun _=>(1:ℝ))|
        (productFiltration (fullReferenceFiltration r w hr hw) signFiltration) n] z)
    (hpT : ∀i n,∀ᵐz∂μ.prod (signPathMeasure σ),z∈G i n→(3/4:ℝ)≤
      (μ.prod (signPathMeasure σ))[(T i n).indicator (fun _=>(1:ℝ))|
        (productFiltration (fullReferenceFiltration r w hr hw) signFiltration) (N₁ i n)] z)
    (hpC : ∀i n,∀ᵐz∂μ.prod (signPathMeasure σ),z∈G i n∩T i n→(1/2:ℝ)≤
      (μ.prod (signPathMeasure σ))[(C i n).indicator (fun _=>(1:ℝ))|
        (productFiltration (fullReferenceFiltration r w hr hw) signFiltration) (N₂ i n)] z)
    (hperformance : ∀i n,∀ᵐz∂μ.prod (signPathMeasure σ),z∈(G i n∩T i n)∩C i n→
      let wc:=fun j=>continuedNoise μ (fullReferenceFiltration r w hr hw) w s n (ENNReal.ofReal (i.2:ℝ)) j z
      let rt:=fun j=>r j z.1
      let sN:=Paper002.closedRun p q truth s_init rt wc (N₂ i n)
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth sN
        (fun j=>rt (N₂ i n+j)) (fun j=>wc (N₂ i n+j)))=O[atTop] (fun l=>(l:ℝ))) ∧
      ((fun l=>∑j∈Finset.range l,(Paper002.closedResidual p q truth sN
        (fun k=>rt (N₂ i n+k)) (fun k=>wc (N₂ i n+k)) j)^2)=o[atTop] (fun l=>(l:ℝ))))
    (hselected : ∀i,∀ᵐω∂μ,ω∈Paper002.closedFailure p q truth s_init r w∩
      jointLocalization μ (fullReferenceFiltration r w hr hw) r w s i→
      ∃times : ℕ→ℕ,Tendsto times atTop atTop ∧ ∀ᶠk in atTop,ω∈A i (times k))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (hσ : 0<σ^2) (hν : 2<ν)
    (hvar : ∀n,positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
      (fun ω=>ENNReal.ofReal (w n ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2)) :
    ∀ᵐω∂μ,
      ((fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j)^2)
        =o[atTop] (fun n=>(n:ℝ))) ∧
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s_init (fun j=>r j ω) (fun j=>w j ω))
        =O[atTop] (fun n=>(n:ℝ))) ∧
      (let e:=fun n=>(∑j∈Finset.range n,
        (((Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j).2.1 0)^2+
          (Paper002.closedInput p q (Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j) (r j ω))^2))/(n:ℝ)
       ∃K : ℝ,0<K ∧ IsBoundedUnder (·≤·) atTop e ∧ limsup e atTop≤K) ∧
      Tendsto (fun n=>(∑j∈Finset.range n,
        ((Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) (j+1)).2.1 0-r j ω)^2)/(n:ℝ))
        atTop (𝓝 (σ^2)) := by
  have hglobal : ∀i n,∀ᵐz∂μ.prod (signPathMeasure σ),z∈(G i n∩T i n)∩C i n→
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s_init (fun j=>r j z.1)
        (fun j=>continuedNoise μ (fullReferenceFiltration r w hr hw) w s n (ENNReal.ofReal (i.2:ℝ)) j z)))
        =O[atTop] (fun l=>(l:ℝ)) ∧
      (fun l=>∑j∈Finset.range l,(Paper002.closedResidual p q truth s_init (fun k=>r k z.1)
        (fun k=>continuedNoise μ (fullReferenceFiltration r w hr hw) w s n (ENNReal.ofReal (i.2:ℝ)) k z) j)^2)
        =o[atTop] (fun l=>(l:ℝ)):=by
    intro i n
    filter_upwards [hperformance i n] with z hz
    intro hs
    have hp:=hz hs
    exact source_actual_rates_from_restart p q truth s_init (fun j=>r j z.1)
      (fun j=>continuedNoise μ (fullReferenceFiltration r w hr hw) w s n (ENNReal.ofReal (i.2:ℝ)) j z)
      (N₂ i n) hp.2 hp.1
  exact source_actual_main_performance_from_recovery_stages μ r w hr hw σ s ν hs hsν href hhigh
    p q truth s_init N₁ N₂ h₁ h₂ A G T C hG hT hC hpG hpT hpC hglobal hselected hB hσ hν hvar

end GramCov.GlobalActual
