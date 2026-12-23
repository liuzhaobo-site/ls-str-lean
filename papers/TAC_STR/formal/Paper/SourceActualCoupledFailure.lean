import Paper.SourceThreeStageOnEntry
import Paper.MainAssembly
import Paper.BurstLocalizedNoise
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter Asymptotics Paper002
open scoped ProbabilityTheory ENNReal BigOperators Topology

-- main.tex:350-366. Actual Paper002 trajectories, original random reference and original moment localization are kept throughout.
theorem source_actual_three_stage_failure_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r w : ℕ→Ω→ℝ)
    (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ s : ℝ) (a b N N₁ N₂ p q : ℕ) (h₁ : N≤N₁) (h₂ : N₁≤N₂)
    (truth : Paper002.Vec (p+(q+1))) (s_init : Paper002.ClosedState p q)
    (A : Set Ω) (G T C : Set (Ω×(ℕ→ℝ)))
    (hG : MeasurableSet[(productFiltration (fullReferenceFiltration r w hr hw) signFiltration) N₁] G)
    (hT : MeasurableSet[(productFiltration (fullReferenceFiltration r w hr hw) signFiltration) N₂] T)
    (hC : MeasurableSet C)
    (hpG : ∀ᵐz∂μ.prod (signPathMeasure σ),z.1∈A→(3/4:ℝ)≤
      (μ.prod (signPathMeasure σ))[G.indicator (fun _=>(1:ℝ))|
        (productFiltration (fullReferenceFiltration r w hr hw) signFiltration) N] z)
    (hpT : ∀ᵐz∂μ.prod (signPathMeasure σ),z∈G→(3/4:ℝ)≤
      (μ.prod (signPathMeasure σ))[T.indicator (fun _=>(1:ℝ))|
        (productFiltration (fullReferenceFiltration r w hr hw) signFiltration) N₁] z)
    (hpC : ∀ᵐz∂μ.prod (signPathMeasure σ),z∈G∩T→(1/2:ℝ)≤
      (μ.prod (signPathMeasure σ))[C.indicator (fun _=>(1:ℝ))|
        (productFiltration (fullReferenceFiltration r w hr hw) signFiltration) N₂] z)
    (hperformance : ∀ᵐz∂μ.prod (signPathMeasure σ),z∈(G∩T)∩C→
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s_init (fun j=>r j z.1)
        (fun j=>continuedNoise μ (fullReferenceFiltration r w hr hw) w s N (ENNReal.ofReal (b:ℝ)) j z)))
        =O[atTop] (fun n=>(n:ℝ)) ∧
      (fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth s_init (fun l=>r l z.1)
        (fun l=>continuedNoise μ (fullReferenceFiltration r w hr hw) w s N (ENNReal.ofReal (b:ℝ)) l z) j)^2)
        =o[atTop] (fun n=>(n:ℝ))) :
    ∀ᵐω∂μ,ω∈A→μ[(Paper002.closedFailure p q truth s_init r w∩
      Paper002.jointLocalization μ (fullReferenceFiltration r w hr hw) r w s (a,b)).indicator
        (fun _=>(1:ℝ))|fullReferenceFiltration r w hr hw N] ω≤3/4 := by
  letI : IsProbabilityMeasure (signPathMeasure σ):=sign_path_probability σ
  let F:=fullReferenceFiltration r w hr hw
  let H:=productFiltration F signFiltration
  let ρ:=μ.prod (signPathMeasure σ)
  let D:=jointLocalization μ F r w s (a,b)
  let E:=Paper002.closedFailure p q truth s_init r w∩D
  let S:=(G∩T)∩C
  have hE : MeasurableSet E:=by
    apply (iSup_le (fun j=>F.le j))
    exact (Paper002.closed_failure_measurable p q truth s_init r w hr hw).inter
      (joint_localization_measurable μ r w hr hw s (a,b))
  have hS : MeasurableSet S:=((H.le N₁ _ hG).inter (H.le N₂ _ hT)).inter hC
  have hdisjoint : ∀ᵐz∂ρ,z∈Prod.fst ⁻¹' E→z∉S:=by
    filter_upwards [hperformance] with z hp
    rintro ⟨hfail,hd⟩ hs
    have heq:=continued_noise_failure_equivalence μ F w r s N (ENNReal.ofReal (b:ℝ))
      z.1 hd.2 z.2 p q truth s_init
    have hf:=heq.mpr hfail
    exact hf (hp hs)
  have hbound:=GramCov.conditional_disjoint_sum_le_one (H N) ρ (H.le N)
    (Prod.fst ⁻¹' E) S (hE.preimage measurable_fst) hS hdisjoint
  have hPS:=three_stage_probability_on_entry (H N) (H N₁) (H N₂) ρ
    (H.mono h₁) (H.mono h₂) (H.le N₂) (Prod.fst ⁻¹' A) G T C hG hT hC hpG hpT hpC
  have hlift:=Paper002.condExp_prod_fst (F N) (signFiltration N) μ (signPathMeasure σ)
    (F.le N) (signFiltration.le N) (E.indicator (fun _=>(1:ℝ)))
    ((integrable_const 1).indicator hE)
  have hp : ∀ᵐz∂ρ,z.1∈A→(μ[E.indicator (fun _=>(1:ℝ))|F N]) z.1≤3/4:=by
    filter_upwards [hbound,hPS,hlift] with z hb hs he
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
