import Paper.MainAssembly
import Paper.BurstLocalizedNoise
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter Asymptotics Paper002
open scoped ProbabilityTheory ENNReal BigOperators Topology

-- Independent replacement clock M; the conditional selection time and stage times are unchanged. Source main.tex:350-366. Actual Paper002 trajectories, original random reference and original moment localization are kept throughout.
theorem source_delayed_localized_failure_from_continued_success {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r w : ℕ→Ω→ℝ)
    (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ s : ℝ) (b N M p q : ℕ) (c : ℝ)
    (truth : Paper002.Vec (p+(q+1))) (s_init : Paper002.ClosedState p q)
    (D : Set Ω) (hD : MeasurableSet D)
    (hDmoment : ∀ω∈D,ω∈momentLocalization μ (Paper002.fullReferenceFiltration r w hr hw) w s b)
    (A : Set Ω) (S : Set (Ω×(ℕ→ℝ))) (hS : MeasurableSet S)
    (hpS : ∀ᵐz∂μ.prod (signPathMeasure σ),z.1∈A→c≤
      (μ.prod (signPathMeasure σ))[S.indicator (fun _=>(1:ℝ))|
        (productFiltration (fullReferenceFiltration r w hr hw) signFiltration) N] z)
    (hperformance : ∀ᵐz∂μ.prod (signPathMeasure σ),z.1∈D→z∈S→
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s_init (fun j=>r j z.1)
        (fun j=>continuedNoise μ (fullReferenceFiltration r w hr hw) w s M (ENNReal.ofReal (b:ℝ)) j z)))
        =O[atTop] (fun n=>(n:ℝ)) ∧
      (fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth s_init (fun l=>r l z.1)
        (fun l=>continuedNoise μ (fullReferenceFiltration r w hr hw) w s M (ENNReal.ofReal (b:ℝ)) l z) j)^2)
        =o[atTop] (fun n=>(n:ℝ))) :
    ∀ᵐω∂μ,ω∈A→μ[(Paper002.closedFailure p q truth s_init r w∩
      D).indicator
        (fun _=>(1:ℝ))|fullReferenceFiltration r w hr hw N] ω≤1-c := by
  letI : IsProbabilityMeasure (signPathMeasure σ):=sign_path_probability σ
  let F:=fullReferenceFiltration r w hr hw
  let H:=productFiltration F signFiltration
  let ρ:=μ.prod (signPathMeasure σ)
  let E:=Paper002.closedFailure p q truth s_init r w∩D
  have hE : MeasurableSet E:=by
    exact ((iSup_le (fun j=>F.le j)) _
      (Paper002.closed_failure_measurable p q truth s_init r w hr hw)).inter hD
  have hdisjoint : ∀ᵐz∂ρ,z∈Prod.fst ⁻¹' E→z∉S:=by
    filter_upwards [hperformance] with z hp
    rintro ⟨hfail,hd⟩ hs
    have heq:=continued_noise_failure_equivalence μ F w r s M (ENNReal.ofReal (b:ℝ))
      z.1 (hDmoment z.1 hd) z.2 p q truth s_init
    have hf:=heq.mpr hfail
    exact hf (hp hd hs)
  have hbound:=GramCov.conditional_disjoint_sum_le_one (H N) ρ (H.le N)
    (Prod.fst ⁻¹' E) S (hE.preimage measurable_fst) hS hdisjoint
  have hlift:=Paper002.condExp_prod_fst (F N) (signFiltration N) μ (signPathMeasure σ)
    (F.le N) (signFiltration.le N) (E.indicator (fun _=>(1:ℝ)))
    ((integrable_const 1).indicator hE)
  have hp : ∀ᵐz∂ρ,z.1∈A→(μ[E.indicator (fun _=>(1:ℝ))|F N]) z.1≤1-c:=by
    filter_upwards [hbound,hpS,hlift] with z hb hs he
    intro hz
    have hs':=hs hz
    have he' : (ρ[(Prod.fst ⁻¹' E).indicator (fun _=>(1:ℝ))|H N]) z=
        (μ[E.indicator (fun _=>(1:ℝ))|F N]) z.1:=by
      simpa only [H,productFiltration,Set.indicator_comp_right] using he
    rw [he'] at hb
    linarith
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with ω hω
  obtain ⟨ξ,hξ⟩:=hω.exists
  exact hξ

end GramCov.GlobalActual
