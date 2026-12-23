import LegacyPaper002.NoiseReplacement
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory ENNReal
namespace Paper002.Moment.BurstWindow

-- latex/main.tex:1004-1011 and original localization/coupling argument: a product-space good event transfers without assuming the localization event is known at the conditioning time.
theorem coupled_conditional_success_lower {Ω Ξ : Type*}
    [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : Filtration ℕ mΩ) (H : Filtration ℕ mΞ) (N : ℕ)
    (D G : Set Ω) (E : Set (Ω×Ξ)) (hD : MeasurableSet[mΩ] D) (hG : MeasurableSet[mΩ] G)
    (hE : MeasurableSet[mΩ.prod mΞ] E) (η : ℝ)
    (hEP : (fun _=>1-η)≤ᵐ[μ.prod ν](μ.prod ν)[E.indicator (fun _=>(1:ℝ))|(F N).prod (H N)])
    (hcouple : ∀ z : Ω×Ξ,z.1∈D → z∈E → z.1∈G) :
    (fun ω=>1-η-(μ[Dᶜ.indicator (fun _=>(1:ℝ))|F N]) ω)≤ᵐ[μ]
      μ[G.indicator (fun _=>(1:ℝ))|F N] := by
  let B:=D∩Gᶜ
  have hB : MeasurableSet[mΩ] B:=hD.inter hG.compl
  have hd : Disjoint (Prod.fst ⁻¹' B : Set (Ω×Ξ)) E := by
    apply Set.disjoint_left.mpr
    rintro ⟨ω,ξ⟩ ⟨hω,hnot⟩ hmem
    exact hnot (hcouple (ω,ξ) hω hmem)
  have hp:=conditional_disjoint_bound (mΩ:=mΩ.prod mΞ) ((F N).prod (H N)) (μ.prod ν)
    (product_sigma_mono _ _ _ _ (F.le N) (H.le N)) _ E (hB.preimage (measurable_fst : @Measurable (Ω×Ξ) Ω (mΩ.prod mΞ) mΩ Prod.fst)) hE hd
  have hlift:=condExp_prod_fst (F N) (H N) μ ν (F.le N) (H.le N) (B.indicator (fun _=>(1:ℝ)))
    ((integrable_const 1).indicator hB)
  have hbprod : ∀ᵐ z ∂μ.prod ν,(μ[B.indicator (fun _=>(1:ℝ))|F N]) z.1≤η := by
    filter_upwards [hp,hlift,hEP] with z hp hl he
    have hl' : ((μ.prod ν)[(Prod.fst ⁻¹' B).indicator (fun _=>(1:ℝ))|(F N).prod (H N)]) z=
        (μ[B.indicator (fun _=>(1:ℝ))|F N]) z.1 := by
      simpa only [Set.indicator_comp_right] using hl
    rw [hl'] at hp
    linarith
  have hb : ∀ᵐ ω ∂μ,(μ[B.indicator (fun _=>(1:ℝ))|F N]) ω≤η := by
    filter_upwards [MeasureTheory.Measure.ae_ae_of_ae_prod hbprod] with ω hω
    obtain ⟨ξ,hξ⟩:=hω.exists
    exact hξ
  have hpoint : ∀ ω : Ω,Gᶜ.indicator (fun _=>(1:ℝ)) ω≤
      B.indicator (fun _=>(1:ℝ)) ω+Dᶜ.indicator (fun _=>(1:ℝ)) ω := by
    intro ω
    by_cases hd : ω∈D <;> by_cases hg : ω∈G <;> simp [B,hd,hg]
  have hmono:=condExp_mono (m:=F N) ((integrable_const 1).indicator hG.compl)
    (((integrable_const 1).indicator hB).add ((integrable_const 1).indicator hD.compl)) (ae_of_all μ hpoint)
  have hadd:=condExp_add (μ:=μ) ((integrable_const (1:ℝ)).indicator hB)
    ((integrable_const (1:ℝ)).indicator hD.compl) (F N)
  have hcomp:=conditional_complement (F N) μ (F.le N) G hG
  filter_upwards [hmono,hadd,hcomp,hb] with ω hmono hadd hcomp hb
  have hadd' : (μ[(B.indicator (fun _=>(1:ℝ))+Dᶜ.indicator (fun _=>(1:ℝ)))|F N]) ω=
      (μ[B.indicator (fun _=>(1:ℝ))|F N]) ω+(μ[Dᶜ.indicator (fun _=>(1:ℝ))|F N]) ω := by
    simpa only [Pi.add_apply] using hadd
  change (μ[Gᶜ.indicator (fun _=>(1:ℝ))|F N]) ω≤
    (μ[(B.indicator (fun _=>(1:ℝ))+Dᶜ.indicator (fun _=>(1:ℝ)))|F N]) ω at hmono
  rw [hcomp,hadd'] at hmono
  linarith

end Paper002.Moment.BurstWindow
