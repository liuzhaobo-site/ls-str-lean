import Paper.SourceDelayedRandomStages
import Paper.GlobalAssembly
import Paper.SourcePerformanceReduction
import LegacyPaper002.GenuineNoise
set_option autoImplicit false
set_option maxHeartbeats 14000000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter Asymptotics Paper002
open scoped ProbabilityTheory ENNReal BigOperators Topology

-- Independent replacement clock M; the conditional selection time and stage times are unchanged. Source main.tex:350-366: actual original model, countable random-envelope localization, known random terminal duration and replacement coupling give all global rates.
theorem source_delayed_main_performance_from_localized_random_stages {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Countable I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r w : ℕ→Ω→ℝ)
    (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ s ν : ℝ)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,
      positiveConditionalMoment (fullReferenceFiltration r w hr hw j) μ
        (fun x=>ENNReal.ofReal (|w j x|^ν)) ω≤ENNReal.ofReal K)
    (p q : ℕ) (truth : Paper002.Vec (p+(q+1))) (s_init : Paper002.ClosedState p q)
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
    (hperformance : ∀i n,∀ᵐz∂μ.prod (signPathMeasure σ),z.1∈D i→z∈G i n∩{x|x∈T i n (t i n x)∩C i n (t i n x)}→
      let wc:=fun j=>continuedNoise μ (fullReferenceFiltration r w hr hw) w s (M i n) (ENNReal.ofReal (b i:ℝ)) j z
      let rt:=fun j=>r j z.1
      let Nt:=N₁ i n+t i n z
      let sN:=Paper002.closedRun p q truth s_init rt wc Nt
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth sN
        (fun j=>rt (Nt+j)) (fun j=>wc (Nt+j)))=O[atTop] (fun l=>(l:ℝ))) ∧
      ((fun l=>∑j∈Finset.range l,(Paper002.closedResidual p q truth sN
        (fun k=>rt (Nt+k)) (fun k=>wc (Nt+k)) j)^2)=o[atTop] (fun l=>(l:ℝ))))
    (hselected : ∀i,∀ᵐω∂μ,ω∈Paper002.closedFailure p q truth s_init r w∩
      D i→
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
  let F:=fullReferenceFiltration r w hr hw
  let E:=Paper002.closedFailure p q truth s_init r w
  have hbound (i : I) : ∀ᵐω∂μ,∀n,ω∈A i n→
      (μ[(E∩D i).indicator (fun _=>(1:ℝ))|F n]) ω≤3/4:=by
    apply ae_all_iff.mpr
    intro n
    exact source_delayed_localized_random_stage_failure_bound μ r w hr hw σ s (b i) n (N₁ i n) (M i n) p q
      (h₁ i n) truth s_init (D i) ((iSup_le (fun j=>F.le j)) _ (hD i)) (hDmoment i) (A i n) (G i n) (hG i n) (T i n) (C i n) (hT i n) (hC i n)
      (t i n) (ht i n) (hpG i n) (hpT i n) (hpC i n) (hperformance i n)
  have hz : μ E=0:=by
    apply GramCov.localized_recovery_null μ F E D
      (Paper002.closed_failure_measurable p q truth s_init r w hr hw)
      hD hcover (3/4) (by norm_num)
    intro i
    filter_upwards [hbound i,hselected i] with ω hb hsel
    intro hω
    obtain ⟨times,htimes,he⟩:=hsel hω
    refine ⟨times,htimes,fun _=>0,tendsto_const_nhds,?_⟩
    filter_upwards [he] with k hk
    simpa only [add_zero] using hb (times k) hk
  have hn : ∀ᵐω∂μ,ω∉E:=by simpa only [ae_iff,not_not] using hz
  have hR : ∀ᵐω∂μ,(fun n=>∑j∈Finset.range n,
      (Paper002.closedResidual p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j)^2)
      =o[atTop] (fun n=>(n:ℝ)):=by
    filter_upwards [hn] with ω hω
    have hh : (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s_init (fun j=>r j ω) (fun j=>w j ω))
        =O[atTop] (fun n=>(n:ℝ))) ∧
      (fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j)^2)
        =o[atTop] (fun n=>(n:ℝ)):=by
      simpa only [E,Paper002.closedFailure,Set.mem_setOf_eq,not_not] using hω
    exact hh.2
  have hW:=Paper002.Moment.GenuineNoise.genuine_noise_square_strong_law μ F w
    (fun n=>full_reference_innovation_measurable r w hr hw n) σ ν hσ hν hvar hhigh
  have hPerf:=GramCov.source_performance_reduction μ p q truth hB (fun _=>s_init) r w (σ^2) href hR hW
  filter_upwards [hR,hPerf] with ω hRω hPω
  exact ⟨hRω,hPω⟩

end GramCov.GlobalActual
