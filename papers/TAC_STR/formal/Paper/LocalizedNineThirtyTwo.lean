import Paper.SourceSelectedConditional
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory

-- main.tex354. First17/24, actual transition7/8 and capture1/2 yield119/384>9/32, preserving the literal source lower bound despite the localization loss.
theorem localized_random_terminal_nine_thirty_two_probability {Ω : Type*}
    (m₀ m₁ : MeasurableSpace Ω) (F : ℕ→MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (h₀₁ : m₀≤m₁)
    (hF : ∀n,m₁≤F n) (hle : ∀n,F n≤mΩ)
    (A G : Set Ω) (hG : MeasurableSet[m₁] G)
    (T C : ℕ→Set Ω) (hT : ∀n,MeasurableSet[F n] (T n)) (hC : ∀n,MeasurableSet (C n))
    (t : Ω→ℕ) (ht : Measurable[m₁] t)
    (hpG : ∀ᵐω∂μ,ω∈A→(17/24:ℝ)≤μ[G.indicator (fun _=>(1:ℝ))|m₀] ω)
    (hpT : ∀ᵐω∂μ,ω∈G→(7/8:ℝ)≤μ[({x|x∈T (t x)}).indicator (fun _=>(1:ℝ))|m₁] ω)
    (hpC : ∀n,∀ᵐω∂μ,ω∈T n→(1/2:ℝ)≤μ[(C n).indicator (fun _=>(1:ℝ))|F n] ω) :
    MeasurableSet (G∩{ω|ω∈T (t ω)∩C (t ω)}) ∧
    ∀ᵐω∂μ,ω∈A→(9/32:ℝ)≤
      μ[(G∩{x|x∈T (t x)∩C (t x)}).indicator (fun _=>(1:ℝ))|m₀] ω := by
  have hm : m₁≤mΩ:=(hF 0).trans (hle 0)
  have hS:=(conditional_selected_event_identity m₁ μ hm (fun n=>T n∩C n)
    (fun n=>(hle n _ (hT n)).inter (hC n)) t ht).1
  have hSC:=conditional_random_terminal_extension m₁ F μ hF hle T C hT hC t ht (1/2) hpC
  have hprob : ∀ᵐω∂μ,ω∈G→(7/16:ℝ)≤
      μ[({x|x∈T (t x)∩C (t x)}).indicator (fun _=>(1:ℝ))|m₁] ω:=by
    filter_upwards [hSC,hpT] with ω hc ht
    intro hg
    have hh:=ht hg
    linarith
  have hext:=GramCov.conditional_event_extension_lower m₀ m₁ μ h₀₁ hm
    G {x|x∈T (t x)∩C (t x)} hG hS (7/16) hprob
  refine ⟨(hm _ hG).inter hS,?_⟩
  filter_upwards [hext,hpG] with ω hb hg
  intro ha
  have hh:=hg ha
  linarith

-- Exact arithmetic used by the actual event application; this is not a claimed stronger raw-window probability.
theorem localized_transition_probability_margin :
    (17/24:ℝ)*(7/8)*(1/2)=119/384 ∧ (9/32:ℝ)<119/384 := by norm_num

end GramCov.GlobalActual
