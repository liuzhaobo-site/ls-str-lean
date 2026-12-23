import Paper.MainAssembly
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory

-- main.tex:350-366. Actual entry estimates are used on their known entry event; outside it a harmless full event gives simultaneous conditional versions without strengthening original hypotheses.
theorem conditional_fallback_probability {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (E G : Set Ω) (hE : MeasurableSet[m] E) (hG : MeasurableSet G) (c : ℝ) (hc : c≤1)
    (hp : ∀ᵐω∂μ,ω∈E→c≤μ[G.indicator (fun _=>(1:ℝ))|m] ω) :
    MeasurableSet ((E∩G)∪Eᶜ) ∧
    (fun _=>c)≤ᵐ[μ]μ[((E∩G)∪Eᶜ).indicator (fun _=>(1:ℝ))|m] := by
  classical
  have hEa : MeasurableSet E:=hm _ hE
  have hS : MeasurableSet ((E∩G)∪Eᶜ):=(hEa.inter hG).union hEa.compl
  have heq : ((E∩G)∪Eᶜ).indicator (fun _=>(1:ℝ))=
      E.indicator (G.indicator (fun _=>(1:ℝ)))+Eᶜ.indicator (fun _=>(1:ℝ)):=by
    funext ω
    by_cases he : ω∈E <;> by_cases hg : ω∈G <;> simp [he,hg]
  have hiG : Integrable (G.indicator (fun _=>(1:ℝ))) μ:=(integrable_const 1).indicator hG
  have hiEG:=hiG.indicator hEa
  have hiEc:Integrable (Eᶜ.indicator (fun _=>(1:ℝ))) μ:=(integrable_const 1).indicator hEa.compl
  have hadd:=condExp_add (μ:=μ) hiEG hiEc m
  have hpull:=condExp_indicator (μ:=μ) hiG hE
  have hcomp:=condExp_indicator (μ:=μ) (integrable_const (1:ℝ)) hE.compl
  refine ⟨hS,?_⟩
  rw [heq]
  filter_upwards [hadd,hpull,hcomp,hp] with ω ha hpull hcomp hp
  rw [ha]
  simp only [Pi.add_apply]
  rw [hpull,hcomp]
  simp only [condExp_const hm]
  by_cases he : ω∈E
  · simpa only [Set.indicator_of_mem he,Set.indicator_of_notMem (show ω∉Eᶜ from fun h=>h he),add_zero] using hp he
  · simpa only [Set.indicator_of_notMem he,Set.indicator_of_mem (show ω∈Eᶜ from he),zero_add] using hc

-- The actual first-stage event is restricted to current eligibility. This prevents early or ineligible dummy branches from entering the final capture implication.
theorem conditional_eligible_event_probability {Ω : Type*} (m₀ m₁ : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (h₀₁ : m₀≤m₁) (h₁ : m₁≤mΩ) (A G : Set Ω)
    (hA : MeasurableSet[m₀] A) (hG : MeasurableSet[m₁] G) (c : ℝ)
    (hp : (fun _=>c)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|m₀]) :
    MeasurableSet[m₁] (A∩G) ∧
    ∀ᵐω∂μ,ω∈A→c≤μ[(A∩G).indicator (fun _=>(1:ℝ))|m₀] ω := by
  classical
  have heq : (A∩G).indicator (fun _=>(1:ℝ))=A.indicator (G.indicator (fun _=>(1:ℝ))):=by
    funext ω
    by_cases ha : ω∈A <;> by_cases hg : ω∈G <;> simp [ha,hg]
  have hCE:=condExp_indicator (μ:=μ) ((integrable_const (1:ℝ)).indicator (h₁ _ hG)) hA
  rw [←heq] at hCE
  refine ⟨(h₀₁ _ hA).inter hG,?_⟩
  filter_upwards [hCE,hp] with ω hCE hp
  intro ha
  rw [hCE,Set.indicator_of_mem ha]
  exact hp

end GramCov.GlobalActual
