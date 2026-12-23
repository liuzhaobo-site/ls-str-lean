import Paper.SourceKnownLocalization
import LegacyPaper002.NoiseReplacement
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory ENNReal Topology

-- main.tex366: D may depend on the whole path; it is never pulled out through the current conditional expectation.
theorem localized_good_event_conditional_lower {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m≤mΩ)
    (D B G T : Set Ω) (hD : MeasurableSet D) (hB : MeasurableSet[m] B)
    (hG : MeasurableSet G) (hT : MeasurableSet T) (a ε : ℝ)
    (hsub : D∩B∩G⊆T)
    (hprob : (fun _=>a)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|m]) :
    ∀ᵐω∂μ,ω∈B→1-ε≤(μ[D.indicator (fun _=>(1:ℝ))|m]) ω→
      a-ε≤(μ[(G∩T).indicator (fun _=>(1:ℝ))|m]) ω := by
  have hB0 : MeasurableSet B:=hm _ hB
  have hiG : Integrable (G.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hG
  have hiGT : Integrable ((G∩T).indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator (hG.inter hT)
  have hiDc : Integrable (Dᶜ.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hD.compl
  have hmono:=condExp_mono (m:=m) ((integrable_const (1:ℝ)).indicator (hB0.inter hG))
    (hiGT.add hiDc) (ae_of_all μ (fun ω=>by
      by_cases hb : ω∈B <;> by_cases hg : ω∈G <;> by_cases hd : ω∈D
      · have ht : ω∈T:=hsub ⟨⟨hd,hb⟩,hg⟩
        simp [hb,hg,hd,ht]
      all_goals by_cases ht : ω∈T <;> simp [hb,hg,hd,ht]))
  have heq : (B∩G).indicator (fun _=>(1:ℝ))=B.indicator (G.indicator (fun _=>(1:ℝ))) := by
    funext ω
    by_cases hb : ω∈B <;> by_cases hg : ω∈G <;> simp [hb,hg]
  rw [heq] at hmono
  have hpull:=condExp_indicator hiG hB
  have hcomp:=@Paper002.conditional_complement Ω m mΩ μ _ hm D hD
  filter_upwards [hmono,hpull,condExp_add hiGT hiDc m,hcomp,hprob] with ω hm hp ha hc hg hb hd
  rw [hp,Set.indicator_of_mem hb,ha] at hm
  simp only [Pi.add_apply] at hm
  rw [hc] at hm
  linarith

end GramCov.GlobalActual
