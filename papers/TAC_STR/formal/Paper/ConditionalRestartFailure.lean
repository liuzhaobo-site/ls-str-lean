import Paper.SourceRestartModel
import Paper.ConditionalNoiseEvents
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open scoped ProbabilityTheory
namespace GramCov.FirCooling

theorem conditional_restart_failure_union {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m n : MeasurableSpace Ω) (hmn : m≤n) (hn : n≤mΩ)
    (E G Bad : Set Ω) (hE : MeasurableSet[m] E) (hG : MeasurableSet[mΩ] G) (hBad : MeasurableSet[mΩ] Bad)
    (R : Ω→ℝ) (hRm : Measurable[m] R) (hRi : Integrable R μ) (hRn : ∀ω,0≤R ω)
    (hp : ∀ᵐω∂μ,ω∈E→ω∈G→μ[Bad.indicator (fun _=>(1:ℝ))|n] ω≤R ω) :
    ∀ᵐω∂μ,ω∈E→μ[Bad.indicator (fun _=>(1:ℝ))|m] ω≤μ[Gᶜ.indicator (fun _=>(1:ℝ))|m] ω+R ω := by
  have hm : m≤mΩ:=hmn.trans hn
  have iBad : Integrable (Bad.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hBad
  have iGc : Integrable (Gᶜ.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hG.compl
  have hOne : μ[Bad.indicator (fun _=>(1:ℝ))|n]≤ᵐ[μ]fun _=>1:=by
    have hh:=condExp_mono (m:=n) iBad (integrable_const (1:ℝ))
      (Filter.Eventually.of_forall (fun ω=>by by_cases hω : ω∈Bad <;> simp [hω]))
    rw [condExp_const hn] at hh
    exact hh
  have hpoint : E.indicator (μ[Bad.indicator (fun _=>(1:ℝ))|n])≤ᵐ[μ]
      E.indicator (fun ω=>Gᶜ.indicator (fun _=>(1:ℝ)) ω+R ω):=by
    filter_upwards [hp,hOne] with ω hp hone
    by_cases he : ω∈E
    · simp only [Set.indicator_of_mem he]
      by_cases hg : ω∈G
      · simpa only [Set.indicator_of_notMem (show ω∉Gᶜ from by simpa only [Set.mem_compl_iff,not_not] using hg),zero_add] using hp he hg
      · simp only [Set.indicator_of_mem (show ω∈Gᶜ from hg)]
        exact hone.trans (le_add_of_nonneg_right (hRn ω))
    · simp only [Set.indicator_of_notMem he,le_refl]
  have hmon:=condExp_mono (m:=m) (integrable_condExp.indicator (hm E hE)) ((iGc.add hRi).indicator (hm E hE)) hpoint
  have hleft:=condExp_indicator (integrable_condExp (μ:=μ) (m:=n) (f:=Bad.indicator (fun _=>(1:ℝ)))) hE
  have hright:=condExp_indicator (iGc.add hRi) hE
  have htower:=condExp_condExp_of_le (μ:=μ) (f:=Bad.indicator (fun _=>(1:ℝ))) hmn hn
  have hadd:=condExp_add iGc hRi m
  have hknown:=condExp_of_stronglyMeasurable hm hRm.stronglyMeasurable hRi
  filter_upwards [hmon,hleft,hright,htower,hadd] with ω hm hl hr ht ha
  intro he
  rw [hl,hr,Set.indicator_of_mem he,Set.indicator_of_mem he,ht,ha,hknown] at hm
  exact hm
end GramCov.FirCooling
