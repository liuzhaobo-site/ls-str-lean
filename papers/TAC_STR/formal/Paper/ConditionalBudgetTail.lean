import Paper.ConditionalEntryIntersection
set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal
namespace GramCov.LocalEnergy

theorem conditional_entry_bad_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m≤mΩ)
    (Entry G Bad : Set Ω) (hEntry : MeasurableSet[m] Entry) (hG : MeasurableSet[mΩ] G) (hBad : MeasurableSet[mΩ] Bad)
    (η : ℝ) (hP : ∀ᵐω∂μ,ω∈Entry→1-η≤μ[G.indicator (fun _=>(1:ℝ))|m] ω)
    (hGood : ∀ᵐω∂μ,ω∈G→ω∈Entry→ω∉Bad) :
    ∀ᵐω∂μ,ω∈Entry→μ[Bad.indicator (fun _=>(1:ℝ))|m] ω≤η := by
  have iBad : Integrable (Bad.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hBad
  have iGc : Integrable (Gᶜ.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hG.compl
  have hpoint : Entry.indicator (Bad.indicator (fun _=>(1:ℝ)))≤ᵐ[μ]
      Entry.indicator (Gᶜ.indicator (fun _=>(1:ℝ))):=by
    filter_upwards [hGood] with ω hg
    by_cases he : ω∈Entry
    · by_cases hω : ω∈G
      · have hb:=hg hω he
        simp [he,hω,hb]
      · by_cases hb : ω∈Bad <;> simp [he,hω,hb]
    · simp [he]
  have hc:=condExp_mono (m:=m) (iBad.indicator (hm Entry hEntry)) (iGc.indicator (hm Entry hEntry)) hpoint
  have hcomp:=@Paper002.conditional_complement Ω m mΩ μ _ hm G hG
  filter_upwards [hc,condExp_indicator iBad hEntry,condExp_indicator iGc hEntry,hcomp,hP] with ω hc hiB hiGc hcomp hp
  intro he
  rw [hiB,hiGc] at hc
  simp only [Set.indicator_of_mem he] at hc
  rw [hcomp] at hc
  have hh:=hp he
  change 1-η≤_ at hh
  linarith
end GramCov.LocalEnergy
