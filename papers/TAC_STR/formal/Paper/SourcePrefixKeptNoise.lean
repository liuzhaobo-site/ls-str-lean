import Paper.SourceContinuedNoiseData
import Paper.SourceBoundedReference
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory
attribute [local instance] sign_path_probability

-- main.tex:350-365. The prefix test is known at N and is implied by the original localization cell.
noncomputable def sourceMomentPrefixKeep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ→Ω→ℝ)
    (s : ℝ) (b N : ℕ) : Set Ω :=
  replacementKeep (fun j=>positiveConditionalMoment (F j) μ
    (fun ω=>ENNReal.ofReal (|w j ω|^s))) 0 (ENNReal.ofReal (b:ℝ)) N

theorem source_moment_prefix_keep_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ→Ω→ℝ)
    (s : ℝ) (b N : ℕ) : MeasurableSet[F N] (sourceMomentPrefixKeep μ F w s b N) := by
  exact replacement_keep_measurable F _ (fun j=>positive_moment_measurable (F j) μ _) 0 N _

theorem source_localization_subset_prefix_keep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ→Ω→ℝ)
    (s : ℝ) (b N : ℕ) : momentLocalization μ F w s b ⊆ sourceMomentPrefixKeep μ F w s b N := by
  intro ω hω j _ _
  exact hω j

theorem source_continued_zero_clock_prefix_agrees {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (r w : ℕ→Ω→ℝ)
    (s : ℝ) (a b N p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s_init : Paper002.ClosedState p q) (ω : Ω) (ξ : ℕ→ℝ)
    (hkeep : ω∈sourceMomentPrefixKeep μ F w s b N)
    (href : ∀j,|r j ω|≤(a:ℝ)) :
    (∀j≤N,continuedNoise μ F w s 0 (ENNReal.ofReal (b:ℝ)) j (ω,ξ)=w j ω) ∧
    (∀n≤N,Paper002.closedRun p q truth s_init
      (fun j=>boundedReference (a:ℝ) (r j) ω)
      (fun j=>continuedNoise μ F w s 0 (ENNReal.ofReal (b:ℝ)) j (ω,ξ)) n=
      Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) n) := by
  classical
  have heq (j : ℕ) (hj : j≤N) :
      continuedNoise μ F w s 0 (ENNReal.ofReal (b:ℝ)) j (ω,ξ)=w j ω := by
    unfold continuedNoise replacementNoise
    apply Set.piecewise_eq_of_mem
    intro l hzero hl
    exact hkeep l hzero (hl.trans hj)
  refine ⟨heq,?_⟩
  intro n hn
  apply Paper002.closed_run_prefix
  · intro j _
    exact bounded_reference_agrees (a:ℝ) (r j) ω (href j)
  · intro j hj
    exact heq j (Nat.le_of_lt (hj.trans_le hn))

theorem source_zero_clock_bounded_continued_data {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (r w : ℕ→Ω→ℝ)
    (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (σ s : ℝ) (hσ : 0<σ^2)
    (hmean : ∀n,μ[w n|F n]=ᵐ[μ]fun _=>0)
    (hvar : ∀n,positiveConditionalMoment (F n) μ (fun ω=>ENNReal.ofReal (w n ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (a b : ℕ) :
    let ρ:=μ.prod (signPathMeasure σ)
    let H:=productFiltration F signFiltration
    let rc:=fun j (z : Ω×(ℕ→ℝ))=>boundedReference (a:ℝ) (r j) z.1
    let wc:=continuedNoise μ F w s 0 (ENNReal.ofReal (b:ℝ))
    (∀j,Measurable[H 0] (rc j)) ∧ (∀j z,|rc j z|≤(a:ℝ)) ∧
    (∀j,Measurable[H (j+1)] (wc j)) ∧
    (∀j,ρ[wc j|H j]=ᵐ[ρ]fun _=>0) ∧
    (∀j,ρ[(fun z=>wc j z^2)|H j]=ᵐ[ρ]fun _=>σ^2) ∧
    (∀j,positiveConditionalMoment (H j) ρ (fun z=>ENNReal.ofReal (|wc j z|^s))≤ᵐ[ρ]
      fun _=>ENNReal.ofReal (max (b:ℝ) (|σ|^s))) := by
  dsimp only
  have hd:=source_continued_noise_data_from_original_variance μ F w hw σ s hσ hmean hvar 0 b
  refine ⟨?_,?_,hd.1,hd.2.1,hd.2.2.1,?_⟩
  · intro j
    exact (@bounded_reference_measurable Ω (F 0) (a:ℝ) (r j) (hr j)).comp measurable_fst
  · intro j z
    exact bounded_reference_bound (a:ℝ) (Nat.cast_nonneg a) (r j) z.1
  · intro j
    exact hd.2.2.2.1 j (Nat.zero_le j)

end GramCov.GlobalActual
