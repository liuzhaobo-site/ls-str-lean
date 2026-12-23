import Paper.SourceNonexitScoreProbability
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
namespace GramCov.Nonexit

-- latex/main.tex:916. Subtract the genuine joint comparison/exit tail from the comparison success probability.
theorem conditional_nonexit_from_actual_score_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω)
    (Entry G Bad : Set Ω) (hG : MeasurableSet[mΩ] G) (hBad : MeasurableSet[mΩ] Bad)
    (η : ℝ) (f : Ω→ℝ)
    (hPG : ∀ᵐω∂μ,ω∈Entry→1-η≤μ[G.indicator (fun _=>(1:ℝ))|m] ω)
    (hTail : μ[(G∩Bad).indicator (fun _=>(1:ℝ))|m]≤ᵐ[μ]f) :
    ∀ᵐω∂μ,ω∈Entry→1-η-f ω≤μ[Badᶜ.indicator (fun _=>(1:ℝ))|m] ω := by
  classical
  have iG:Integrable (G.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hG
  have iB:Integrable (Badᶜ.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hBad.compl
  have iGB:Integrable ((G∩Bad).indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator (hG.inter hBad)
  have hp : G.indicator (fun _=>(1:ℝ))≤ᵐ[μ](Badᶜ.indicator (fun _=>(1:ℝ))+(G∩Bad).indicator (fun _=>(1:ℝ))):=by
    filter_upwards [] with ω
    by_cases h1:ω∈G <;> by_cases h2:ω∈Bad <;> simp [h1,h2]
  have hc:=condExp_mono (m:=m) iG (iB.add iGB) hp
  filter_upwards [hc,condExp_add iB iGB m,hPG,hTail] with ω hc hadd hpg htail
  intro he
  rw [hadd] at hc
  simp only [Pi.add_apply] at hc
  have hg:=hpg he
  linarith only [hc,hg,htail]

end GramCov.Nonexit
