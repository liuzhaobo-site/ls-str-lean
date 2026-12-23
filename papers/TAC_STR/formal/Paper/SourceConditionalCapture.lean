import Paper.SourceNonexitProbability
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
namespace GramCov.Nonexit

theorem conditional_nonexit_from_entry_score_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (Entry G Bad : Set Ω) (hEntry : MeasurableSet[m] Entry)
    (hG : MeasurableSet[mΩ] G) (hBad : MeasurableSet[mΩ] Bad)
    (η : ℝ) (f : Ω→ℝ)
    (hPG : ∀ᵐω∂μ,ω∈Entry→1-η≤μ[G.indicator (fun _=>(1:ℝ))|m] ω)
    (hTail : ∀ᵐω∂μ,ω∈Entry→μ[((G∩Entry)∩Bad).indicator (fun _=>(1:ℝ))|m] ω≤f ω) :
    ∀ᵐω∂μ,ω∈Entry→1-η-f ω≤μ[Badᶜ.indicator (fun _=>(1:ℝ))|m] ω := by
  classical
  let GE:=G∩Entry
  have hfun : GE.indicator (fun _=>(1:ℝ))=Entry.indicator (G.indicator (fun _=>(1:ℝ))):=by
    funext ω
    by_cases hg:ω∈G <;> by_cases he:ω∈Entry <;> simp [GE,hg,he]
  have iG : Integrable (G.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hG
  have hCE:=condExp_indicator iG hEntry
  rw [←hfun] at hCE
  have hEE : MeasurableSet[mΩ] Entry := hm _ hEntry
  have hEGBad:Integrable ((GE∩Bad).indicator (fun _=>(1:ℝ))) μ:=
    (integrable_const _).indicator ((hG.inter hEE).inter hBad)
  have iBadc:Integrable (Badᶜ.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hBad.compl
  have hpoint: GE.indicator (fun _=>(1:ℝ))≤ᵐ[μ](Badᶜ.indicator (fun _=>(1:ℝ))+(GE∩Bad).indicator (fun _=>(1:ℝ))):=by
    filter_upwards [] with ω
    by_cases hg:ω∈GE <;> by_cases hb:ω∈Bad <;> simp [hg,hb]
  have iGE:Integrable (GE.indicator (fun _=>(1:ℝ))) μ:=
    (integrable_const _).indicator (hG.inter hEE)
  have hc:=condExp_mono (m:=m) iGE (iBadc.add hEGBad) hpoint
  filter_upwards [hc,condExp_add iBadc hEGBad m,hCE,hPG,hTail] with ω hc hadd hce hpg htail
  intro he
  rw [hadd] at hc
  simp only [Pi.add_apply] at hc
  simp only [Set.indicator_of_mem he] at hce
  have hg:=hpg he
  have ht:=htail he
  change μ[(GE∩Bad).indicator (fun _=>(1:ℝ))|m] ω≤f ω at ht
  rw [←hce] at hg
  linarith only [hc,hg,ht]

end GramCov.Nonexit
