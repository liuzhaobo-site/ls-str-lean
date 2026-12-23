import Paper.SourceActualCoupledFailure
import Paper.GlobalAssembly
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter Asymptotics Paper002
open scoped ProbabilityTheory ENNReal BigOperators Topology

-- main.tex:350-366. This global implication derives the countable cover, 9/32 and failure/success disjointness internally from actual three-stage trajectory conclusions.
theorem source_actual_performance_from_recovery_stages {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
      ∃times : ℕ→ℕ,Tendsto times atTop atTop ∧ ∀ᶠk in atTop,ω∈A i (times k)) :
    ∀ᵐω∂μ,
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s_init (fun j=>r j ω) (fun j=>w j ω)))
        =O[atTop] (fun n=>(n:ℝ)) ∧
      (fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j)^2)
        =o[atTop] (fun n=>(n:ℝ)) := by
  let F:=fullReferenceFiltration r w hr hw
  let D:=jointLocalization μ F r w s
  let E:=Paper002.closedFailure p q truth s_init r w
  have hbound (i : ℕ×ℕ) : ∀ᵐω∂μ,∀n,ω∈A i n→
      (μ[(E∩D i).indicator (fun _=>(1:ℝ))|F n]) ω≤3/4:=by
    apply ae_all_iff.mpr
    intro n
    exact source_actual_three_stage_failure_bound μ r w hr hw σ s i.1 i.2 n (N₁ i n) (N₂ i n)
      p q (h₁ i n) (h₂ i n) truth s_init (A i n) (G i n) (T i n) (C i n)
      (hG i n) (hT i n) (hC i n) (hpG i n) (hpT i n) (hpC i n) (hperformance i n)
  have hz : μ E=0:=by
    apply GramCov.localized_recovery_null μ F E D
      (Paper002.closed_failure_measurable p q truth s_init r w hr hw)
      (fun i=>joint_localization_measurable μ r w hr hw s i)
      (joint_localization_cover μ r w hr hw s ν hs hsν href hhigh) (3/4) (by norm_num)
    intro i
    filter_upwards [hbound i,hselected i] with ω hb hsel
    intro hω
    obtain ⟨times,ht,he⟩:=hsel hω
    refine ⟨times,ht,fun _=>0,tendsto_const_nhds,?_⟩
    filter_upwards [he] with k hk
    simpa only [add_zero] using hb (times k) hk
  have hn : ∀ᵐω∂μ,ω∉E:=by simpa only [ae_iff,not_not] using hz
  filter_upwards [hn] with ω hω
  simpa only [E,Paper002.closedFailure,Set.mem_setOf_eq,not_not] using hω

end GramCov.GlobalActual
