import Paper.SourceLocalizedSuccessTransfer
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
namespace GramCov.FirCooling

-- main.tex:350-366. A real restart budget transfers without making the localization event initially known.
theorem conditional_coupled_failure_budget {Ω Ξ : Type*}
    (m : MeasurableSpace Ω) (n : MeasurableSpace Ξ)
    [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : m≤mΩ) (hn : n≤mΞ)
    (E : Set Ω) (Fail : Set (Ω×Ξ)) (Entry : Set Ω) (B : Ω→ℝ)
    (hE : MeasurableSet E) (hFail : MeasurableSet Fail)
    (htransfer : ∀ᵐz∂μ.prod ν,z.1∈E→z∈Fail)
    (hbudget : ∀ᵐz∂μ.prod ν,z.1∈Entry→
      (μ.prod ν)[Fail.indicator (fun _=>(1:ℝ))|m.prod n] z≤B z.1) :
    ∀ᵐω∂μ,ω∈Entry→μ[E.indicator (fun _=>(1:ℝ))|m] ω≤B ω := by
  classical
  have hEf : MeasurableSet (Prod.fst ⁻¹' E : Set (Ω×Ξ)):=hE.preimage measurable_fst
  have hpoint : (Prod.fst ⁻¹' E).indicator (fun _=>(1:ℝ))≤ᵐ[μ.prod ν]
      Fail.indicator (fun _=>(1:ℝ)):=by
    filter_upwards [htransfer] with z hz
    by_cases he : z.1∈E
    · simp only [Set.indicator_of_mem (show z∈Prod.fst ⁻¹' E from he),Set.indicator_of_mem (hz he)]
      exact le_rfl
    · simp only [Set.indicator_of_notMem (show z∉Prod.fst ⁻¹' E from he)]
      exact Set.indicator_nonneg (fun _ _=>zero_le_one) z
  have hmono:=condExp_mono (m:=m.prod n) ((integrable_const (1:ℝ)).indicator hEf)
    ((integrable_const (1:ℝ)).indicator hFail) hpoint
  have hlift:=Paper002.condExp_prod_fst m n μ ν hm hn (E.indicator (fun _=>(1:ℝ)))
    ((integrable_const (1:ℝ)).indicator hE)
  have hp : ∀ᵐz∂μ.prod ν,z.1∈Entry→μ[E.indicator (fun _=>(1:ℝ))|m] z.1≤B z.1:=by
    filter_upwards [hmono,hlift,hbudget] with z hmon hl hb
    intro he
    have hl' : (μ.prod ν)[(Prod.fst ⁻¹' E).indicator (fun _=>(1:ℝ))|m.prod n] z=
      μ[E.indicator (fun _=>(1:ℝ))|m] z.1:=by
      simpa only [Set.indicator_comp_right] using hl
    rw [hl'] at hmon
    exact hmon.trans (hb he)
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with ω hω
  obtain ⟨ξ,hξ⟩:=hω.exists
  exact hξ
end GramCov.FirCooling
