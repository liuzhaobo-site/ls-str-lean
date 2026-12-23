import Paper.RecoveryEvents
set_option autoImplicit false
namespace GramCov.GlobalActual
open MeasureTheory Filter
open scoped ProbabilityTheory

-- main.tex:354-366. Only the first-stage bound is restricted to the currently known burst-entry event.
theorem three_stage_probability_on_entry {Ω : Type*} (m₀ m₁ m₂ : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (h₀₁ : m₀≤m₁) (h₁₂ : m₁≤m₂) (h₂ : m₂≤mΩ) (A G T C : Set Ω)
    (hG : MeasurableSet[m₁] G) (hT : MeasurableSet[m₂] T) (hC : MeasurableSet C)
    (hpG : ∀ᵐω∂μ,ω∈A→(3/4:ℝ)≤μ[G.indicator (fun _=>(1:ℝ))|m₀] ω)
    (hpT : ∀ᵐω∂μ,ω∈G→(3/4:ℝ)≤μ[T.indicator (fun _=>(1:ℝ))|m₁] ω)
    (hpC : ∀ᵐω∂μ,ω∈G∩T→(1/2:ℝ)≤μ[C.indicator (fun _=>(1:ℝ))|m₂] ω) :
    ∀ᵐω∂μ,ω∈A→(9/32:ℝ)≤μ[((G∩T)∩C).indicator (fun _=>(1:ℝ))|m₀] ω := by
  have hGT:=GramCov.conditional_event_extension_lower m₀ m₁ μ h₀₁ (h₁₂.trans h₂)
    G T hG (h₂ _ hT) (3/4) hpT
  have hGTC:=GramCov.conditional_event_extension_lower m₀ m₂ μ (h₀₁.trans h₁₂) h₂
    (G∩T) C ((h₁₂ _ hG).inter hT) hC (1/2) hpC
  filter_upwards [hpG,hGT,hGTC] with ω hg ht hc
  intro ha
  have hh:=hg ha
  nlinarith

end GramCov.GlobalActual
