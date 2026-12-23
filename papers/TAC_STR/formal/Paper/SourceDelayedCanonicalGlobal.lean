import Paper.SourceDelayedGlobalAssembly
import Paper.SourceActualCoupledCanonicalLocal
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace GramCov.GlobalActual
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Asymptotics Paper002 Paper002.Moment
  GramCov.SourceWeak GramCov.FrozenTracking GramCov.FrozenDerivative GramCov.LocalEnergy
open scoped ProbabilityTheory ENNReal BigOperators Topology
universe u

-- Independent replacement clock M; the conditional selection time and stage times are unchanged. Source main.tex:350-366. Original typed Guo hypotheses prove all performance after actual canonical capture internally; only actual three-stage probabilities and eligible selected times remain upstream.
theorem source_delayed_canonical_global_recovery
    (guo : Paper002.Moment.GuoGlobal.GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) :
    ∃δ : ℝ,0<δ ∧ ∀{Ω I : Type u}[mΩ : MeasurableSpace Ω][Countable I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r w : ℕ→Ω→ℝ)
    (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ s ν : ℝ)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,
      positiveConditionalMoment (fullReferenceFiltration r w hr hw j) μ
        (fun x=>ENNReal.ofReal (|w j x|^ν)) ω≤ENNReal.ofReal K)
    (s_init : Paper002.ClosedState p q) (hI : s_init.1.2.PosDef)
    (b : I→ℕ) (D : I→Set Ω)
    (hD : ∀i,MeasurableSet[⨆n,Paper002.fullReferenceFiltration r w hr hw n] (D i))
    (hDmoment : ∀i,∀ω∈D i,ω∈momentLocalization μ (Paper002.fullReferenceFiltration r w hr hw) w s (b i))
    (hcover : ∀ᵐω∂μ,∃i,ω∈D i)
    (N₁ : I→ℕ→ℕ) (h₁ : ∀i n,n≤N₁ i n) (M : I→ℕ→ℕ)
    (A : I→ℕ→Set Ω) (G : I→ℕ→Set (Ω×(ℕ→ℝ)))
    (hG : ∀i n,MeasurableSet[(productFiltration (fullReferenceFiltration r w hr hw) signFiltration) (N₁ i n)] (G i n))
    (T C : I→ℕ→ℕ→Set (Ω×(ℕ→ℝ)))
    (hT : ∀i n j,MeasurableSet[(productFiltration (fullReferenceFiltration r w hr hw) signFiltration) (N₁ i n+j)] (T i n j))
    (hC : ∀i n j,MeasurableSet (C i n j))
    (t : I→ℕ→(Ω×(ℕ→ℝ))→ℕ)
    (ht : ∀i n,Measurable[(productFiltration (fullReferenceFiltration r w hr hw) signFiltration) (N₁ i n)] (t i n))
    (hpG : ∀i n,∀ᵐz∂μ.prod (signPathMeasure σ),z.1∈A i n→(17/24:ℝ)≤
      (μ.prod (signPathMeasure σ))[(G i n).indicator (fun _=>(1:ℝ))|
        (productFiltration (fullReferenceFiltration r w hr hw) signFiltration) n] z)
    (hpT : ∀i n,∀ᵐz∂μ.prod (signPathMeasure σ),z∈G i n→(3/4:ℝ)≤
      (μ.prod (signPathMeasure σ))[({x|x∈T i n (t i n x)}).indicator (fun _=>(1:ℝ))|
        (productFiltration (fullReferenceFiltration r w hr hw) signFiltration) (N₁ i n)] z)
    (hpC : ∀i n j,∀ᵐz∂μ.prod (signPathMeasure σ),z∈T i n j→(1/2:ℝ)≤
      (μ.prod (signPathMeasure σ))[(C i n j).indicator (fun _=>(1:ℝ))|
        (productFiltration (fullReferenceFiltration r w hr hw) signFiltration) (N₁ i n+j)] z)
    (hcapture : ∀i n,∀ᵐz∂μ.prod (signPathMeasure σ),z.1∈D i→z∈G i n∩{x|x∈T i n (t i n x)∩C i n (t i n x)}→
      ∀j,‖WithLp.toLp 2 (coordinateVector (canonicalError p q m k truth
        (Paper002.closedRun p q truth s_init (fun l=>r l z.1)
          (fun l=>continuedNoise μ (Paper002.fullReferenceFiltration r w hr hw) w s (M i n) (ENNReal.ofReal (b i:ℝ)) l z)
          (N₁ i n+t i n z+j)).1.1 Ac Bc S W hbij))‖≤δ)
    (hselected : ∀i,∀ᵐω∂μ,ω∈Paper002.closedFailure p q truth s_init r w∩
      D i→
      ∃times : ℕ→ℕ,Tendsto times atTop atTop ∧ ∀ᶠk in atTop,ω∈A i (times k))
    (hσ : 0<σ^2) (hν : 2<ν)
    (hvar : ∀n,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw n) μ
      (fun ω=>ENNReal.ofReal (w n ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hmean : ∀n,μ[w n|Paper002.fullReferenceFiltration r w hr hw n]=ᵐ[μ]fun _=>0)
    (hdefined : ∀ᵐω∂μ,∀n,Paper002.closedGain p q
      (Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) n)≠0),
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
  obtain ⟨δ,hδ,hCapture⟩:=source_actual_coupled_canonical_local_capture guo p q truth hB m k Ac Bc S W hbij
  refine ⟨δ,hδ,?_⟩
  intro Ω I mΩ instI μ instμ r w hr hw σ s ν href hhigh s_init hI b D hD hDmoment hcover
    N₁ h₁ M A G hG T C hT hC t ht hpG hpT hpC hcapture hselected hσ hν hvar hmean hdefined
  let F:=Paper002.fullReferenceFiltration r w hr hw
  have hcap:=hCapture μ F s_init hI r w
    (fun n=>Paper002.full_reference_measurable r w hr hw n 0)
    (fun n=>Paper002.full_reference_innovation_measurable r w hr hw n)
    σ ν hσ hν hmean hvar hhigh href hdefined s
  have hperformance : ∀i n,∀ᵐz∂μ.prod (signPathMeasure σ),z.1∈D i→z∈G i n∩{x|x∈T i n (t i n x)∩C i n (t i n x)}→
      let wc:=fun j=>continuedNoise μ F w s (M i n) (ENNReal.ofReal (b i:ℝ)) j z
      let rt:=fun j=>r j z.1
      let Nt:=N₁ i n+t i n z
      let sN:=Paper002.closedRun p q truth s_init rt wc Nt
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth sN
        (fun j=>rt (Nt+j)) (fun j=>wc (Nt+j)))=O[atTop] (fun l=>(l:ℝ))) ∧
      ((fun l=>∑j∈Finset.range l,(Paper002.closedResidual p q truth sN
        (fun j=>rt (Nt+j)) (fun j=>wc (Nt+j)) j)^2)=o[atTop] (fun l=>(l:ℝ))):=by
    intro i n
    filter_upwards [hcap,hcapture i n] with z hp hc
    intro hd hs
    exact hp (b i) (M i n) (N₁ i n+t i n z) (hDmoment i z.1 hd) (hc hd hs)
  exact source_delayed_main_performance_from_localized_random_stages μ r w hr hw σ s ν href hhigh
    p q truth s_init b D hD hDmoment hcover N₁ h₁ M A G hG T C hT hC t ht hpG hpT hpC
    hperformance hselected hB hσ hν hvar

end GramCov.GlobalActual
