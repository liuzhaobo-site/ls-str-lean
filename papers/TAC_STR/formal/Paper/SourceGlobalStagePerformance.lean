import Paper.SourceGlobalStageAssembly
import Paper.SourcePerformanceReduction
import LegacyPaper002.GenuineNoise
set_option autoImplicit false
set_option maxHeartbeats 9000000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter Asymptotics Paper002
open scoped ProbabilityTheory ENNReal BigOperators Topology

-- main.tex:350-366 and original performance conclusion: all tracking and stability rates are for the actual Paper002 closed loop.
theorem source_actual_main_performance_from_recovery_stages {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s_init (fun j=>r j z.1)
        (fun j=>continuedNoise μ (fullReferenceFiltration r w hr hw) w s n (ENNReal.ofReal (i.2:ℝ)) j z)))
        =O[atTop] (fun l=>(l:ℝ)) ∧
      (fun l=>∑j∈Finset.range l,(Paper002.closedResidual p q truth s_init (fun k=>r k z.1)
        (fun k=>continuedNoise μ (fullReferenceFiltration r w hr hw) w s n (ENNReal.ofReal (i.2:ℝ)) k z) j)^2)
        =o[atTop] (fun l=>(l:ℝ)))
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
  have hRates:=source_actual_performance_from_recovery_stages μ r w hr hw σ s ν hs hsν href hhigh
    p q truth s_init N₁ N₂ h₁ h₂ A G T C hG hT hC hpG hpT hpC hperformance hselected
  have hR : ∀ᵐω∂μ,(fun n=>∑j∈Finset.range n,
      (Paper002.closedResidual p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j)^2)
      =o[atTop] (fun n=>(n:ℝ)):=hRates.mono (fun _ h=>h.2)
  have hW:=Paper002.Moment.GenuineNoise.genuine_noise_square_strong_law μ
    (fullReferenceFiltration r w hr hw) w (fun n=>full_reference_innovation_measurable r w hr hw n)
    σ ν hσ hν hvar hhigh
  have hPerf:=GramCov.source_performance_reduction μ p q truth hB (fun _=>s_init) r w (σ^2) href hR hW
  filter_upwards [hR,hPerf] with ω hRω hPω
  exact ⟨hRω,hPω⟩

end GramCov.GlobalActual
