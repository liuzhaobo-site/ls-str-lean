import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace GramCov
open MeasureTheory Filter
open scoped ProbabilityTheory

theorem conditional_event_extension_lower {Ω : Type*} (m₀ m₁ : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (h₀₁ : m₀ ≤ m₁) (h₁ : m₁ ≤ mΩ) (A B : Set Ω)
    (hA : MeasurableSet[m₁] A) (hB : MeasurableSet B) (b : ℝ)
    (hconditional : ∀ᵐ ω ∂μ, ω ∈ A → b ≤ μ[B.indicator (fun _ => (1:ℝ)) | m₁] ω) :
    (fun ω => b*μ[A.indicator (fun _ => (1:ℝ)) | m₀] ω) ≤ᵐ[μ]
      μ[(A∩B).indicator (fun _ => (1:ℝ)) | m₀] := by
  classical
  have hiA : Integrable (A.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const 1).indicator (h₁ _ hA)
  have hiB : Integrable (B.indicator (fun _ => (1:ℝ))) μ := (integrable_const 1).indicator hB
  have he : A.indicator (B.indicator (fun _ => (1:ℝ)))=(A∩B).indicator (fun _ => (1:ℝ)) := by
    funext ω
    by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha,hb]
  have hce := condExp_indicator hiB hA
  rw [he] at hce
  have hpoint : b • (A.indicator (fun _ => (1:ℝ))) ≤ᵐ[μ]
      μ[(A∩B).indicator (fun _ => (1:ℝ)) | m₁] := by
    filter_upwards [hce,hconditional] with ω he hc
    rw [he]
    by_cases ha : ω ∈ A
    · simpa [ha] using hc ha
    · simp [ha]
  have hmono := condExp_mono (m := m₀) (hiA.smul b) integrable_condExp hpoint
  have ht := condExp_condExp_of_le (μ := μ) (f := (A∩B).indicator (fun _ => (1:ℝ))) h₀₁ h₁
  filter_upwards [hmono,ht,condExp_smul (μ := μ) b (A.indicator (fun _ => (1:ℝ))) m₀] with ω hm ht hs
  simpa only [ht,hs,Pi.smul_apply,smul_eq_mul] using hm

theorem three_stage_recovery_probability {Ω : Type*} (m₀ m₁ m₂ : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (h₀₁ : m₀ ≤ m₁) (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ mΩ) (G T C : Set Ω)
    (hG : MeasurableSet[m₁] G) (hT : MeasurableSet[m₂] T) (hC : MeasurableSet C)
    (hpG : (fun _ => (3/4:ℝ)) ≤ᵐ[μ] μ[G.indicator (fun _ => (1:ℝ)) | m₀])
    (hpT : ∀ᵐ ω ∂μ, ω ∈ G → (3/4:ℝ) ≤ μ[T.indicator (fun _ => (1:ℝ)) | m₁] ω)
    (hpC : ∀ᵐ ω ∂μ, ω ∈ G∩T → (1/2:ℝ) ≤ μ[C.indicator (fun _ => (1:ℝ)) | m₂] ω) :
    (fun _ => (9/32:ℝ)) ≤ᵐ[μ] μ[((G∩T)∩C).indicator (fun _ => (1:ℝ)) | m₀] := by
  have hGT := conditional_event_extension_lower m₀ m₁ μ h₀₁ (h₁₂.trans h₂) G T hG (h₂ _ hT) (3/4) hpT
  have hGTC := conditional_event_extension_lower m₀ m₂ μ (h₀₁.trans h₁₂) h₂ (G∩T) C
    ((h₁₂ _ hG).inter hT) hC (1/2) hpC
  filter_upwards [hpG,hGT,hGTC] with ω hG hT hC
  nlinarith

theorem failure_bound_from_recovery {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E S : Set Ω) (hE : MeasurableSet E) (hS : MeasurableSet S) (hdisjoint : ∀ᵐ ω ∂μ, ω ∈ E → ω ∉ S)
    (hsuccess : (fun _ => (9/32:ℝ)) ≤ᵐ[μ] μ[S.indicator (fun _ => (1:ℝ)) | m]) :
    μ[E.indicator (fun _ => (1:ℝ)) | m] ≤ᵐ[μ] (fun _ => (3/4:ℝ)) := by
  classical
  have hiS : Integrable (S.indicator (fun _ => (1:ℝ))) μ := (integrable_const 1).indicator hS
  have hiE : Integrable (E.indicator (fun _ => (1:ℝ))) μ := (integrable_const 1).indicator hE
  have hp : E.indicator (fun _ => (1:ℝ)) ≤ᵐ[μ] (fun _ => (1:ℝ))-S.indicator (fun _ => (1:ℝ)) := by
    filter_upwards [hdisjoint] with ω hdisj
    by_cases he : ω ∈ E
    · have hs : ω ∉ S := hdisj he
      simp [he,hs]
    · by_cases hs : ω ∈ S <;> simp [he,hs]
  have hmono := condExp_mono (m := m) hiE ((integrable_const 1).sub hiS) hp
  have hsub := condExp_sub (μ := μ) (integrable_const (1:ℝ)) hiS m
  filter_upwards [hmono,hsub,hsuccess] with ω hm' hsub hs
  simp only [condExp_const hm,Pi.sub_apply] at hsub
  rw [hsub] at hm'
  linarith

end GramCov
