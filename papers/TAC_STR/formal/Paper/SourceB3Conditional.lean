import Paper.ConditionalEntryIntersection
set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal
namespace GramCov.RecordMeasure

theorem conditional_intersection_on_entry_pair {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m≤mΩ)
    (A B Entry : Set Ω) (hA : MeasurableSet[mΩ] A) (hB : MeasurableSet[mΩ] B) (a b : ℝ)
    (h1 : ∀ᵐω∂μ,ω∈Entry→1-a≤μ[A.indicator (fun _=>(1:ℝ))|m] ω)
    (h2 : ∀ᵐω∂μ,ω∈Entry→1-b≤μ[B.indicator (fun _=>(1:ℝ))|m] ω) :
    ∀ᵐω∂μ,ω∈Entry→1-(a+b)≤μ[(A∩B).indicator (fun _=>(1:ℝ))|m] ω := by
  have iA : Integrable (A.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hA
  have iB : Integrable (B.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hB
  have iAB : Integrable ((A∩B).indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator (hA.inter hB)
  have hp : (A.indicator (fun _=>(1:ℝ))+B.indicator (fun _=>(1:ℝ)))≤ᵐ[μ]
      ((A∩B).indicator (fun _=>(1:ℝ))+fun _=>1):=ae_of_all μ (fun ω=>by
    by_cases ha : ω∈A <;> by_cases hb : ω∈B <;> simp [ha,hb])
  have hc:=condExp_mono (m:=m) (iA.add iB) (iAB.add (integrable_const (1:ℝ))) hp
  filter_upwards [hc,condExp_add iA iB m,condExp_add iAB (integrable_const (1:ℝ)) m,h1,h2]
    with ω hc hsum hinter h1 h2
  intro hentry
  rw [hsum,hinter,condExp_const hm] at hc
  simp only [Pi.add_apply] at hc
  have hh1:=h1 hentry
  have hh2:=h2 hentry
  linarith

end GramCov.RecordMeasure
