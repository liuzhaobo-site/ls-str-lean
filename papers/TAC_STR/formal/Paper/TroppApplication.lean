import Paper.ConditionalMGF
import Paper.MatrixDeviation

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory Filter
open scoped GramCov MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology

noncomputable def troppExponent {Ω : Type*} {d : ℕ}
    (X V : ℕ → Ω → Mat d) (g : ℝ → ℝ) (θ : ℝ) (n : ℕ) (ω : Ω) : Mat d :=
  θ • (∑ j ∈ Finset.range n, X j ω)-g θ • (∑ j ∈ Finset.range n, V j ω)
noncomputable def troppTraceProcess {Ω : Type*} {d : ℕ}
    (X V : ℕ → Ω → Mat d) (g : ℝ → ℝ) (θ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Matrix.trace (NormedSpace.exp ℝ (troppExponent X V g θ n ω))

-- Original Tropp2011 Lemma2.1 supermartingale assertion, under its original
-- adapted/self-adjoint/predictable/conditional-log-MGF hypotheses.
-- Integrability spells out the finite matrix conditional exponential moments.
-- This Prop is an explicit external premise, never a local proof declaration.
def TroppLemma21 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (d : ℕ) : Prop :=
  ∀ (X V : ℕ → Ω → Mat d) (g : ℝ → ℝ),
  (∀ n, StronglyMeasurable[ℱ (n+1)] (X n)) →
  (∀ n, StronglyMeasurable[ℱ n] (V n)) →
  (∀ n ω, (X n ω).IsHermitian) → (∀ n ω, (V n ω).IsHermitian) →
  (∀ θ, 0<θ → 0≤g θ) →
  (∀ (n : ℕ) (θ : ℝ), 0<θ → ∀ i j, Integrable (fun ω => NormedSpace.exp ℝ (θ • X n ω) i j) μ) →
  (∀ (n : ℕ) (θ : ℝ), 0<θ → ∀ᵐ ω ∂μ,
    CFC.log (conditionalMatrix (ℱ n) μ (fun ω => NormedSpace.exp ℝ (θ • X n ω)) ω) ≤ g θ • V n ω) →
  ∀ θ, 0<θ → Supermartingale (troppTraceProcess X V g θ) ℱ μ

noncomputable def symmetricConditionalMatrix {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ} (Z : Ω → Mat d) (ω : Ω) : Mat d :=
  (1/2:ℝ) • (conditionalMatrix m μ Z ω+(conditionalMatrix m μ Z ω)ᵀ)

theorem symmetric_conditional_hermitian {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ} (Z : Ω → Mat d) (ω : Ω) :
    (symmetricConditionalMatrix m μ Z ω).IsHermitian := by
  ext i j
  simp [symmetricConditionalMatrix,conjTranspose_apply,add_comm]
  ring

theorem symmetric_conditional_measurable {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ} (Z : Ω → Mat d) :
    StronglyMeasurable[m] (symmetricConditionalMatrix m μ Z) := by
  let f := symmetricConditionalMatrix m μ Z
  have hc (i j : Fin d) : @Measurable Ω ℝ m _ (fun ω => f ω i j) := by
    have h₁ : StronglyMeasurable[m] (fun ω => μ[fun ω => Z ω i j | m] ω) := stronglyMeasurable_condExp
    have h₂ : StronglyMeasurable[m] (fun ω => μ[fun ω => Z ω j i | m] ω) := stronglyMeasurable_condExp
    exact ((h₁.add h₂).const_mul (1/2:ℝ)).measurable
  have hf : @Measurable Ω (Mat d) m _ f := by
    letI : MeasurableSpace Ω := m
    exact measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j => hc i j))
  exact hf.stronglyMeasurable

theorem symmetric_conditional_eq {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ} (Z : Ω → Mat d)
    (hZ : ∀ᵐ ω ∂μ, (Z ω).IsHermitian) :
    symmetricConditionalMatrix m μ Z =ᵐ[μ] conditionalMatrix m μ Z := by
  filter_upwards [conditional_matrix_hermitian m μ Z hZ] with ω hH
  ext i j
  have hh : conditionalMatrix m μ Z ω j i=conditionalMatrix m μ Z ω i j := by
    simpa only [conjTranspose_apply,star_trivial] using congrArg (fun B : Mat d => B i j) hH
  simp only [symmetricConditionalMatrix,Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,smul_eq_mul,hh]
  ring

theorem tropp_normalized_supermartingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {d : ℕ}
    (hTropp : TroppLemma21 μ ℱ d) (Z : ℕ → Ω → Mat d)
    (hZ : ∀ n, StronglyMeasurable[ℱ (n+1)] (Z n))
    (h0 : ∀ n ω, 0 ≤ Z n ω) (h1 : ∀ n ω, Z n ω ≤ 1) :
    Supermartingale (troppTraceProcess (fun n ω => -Z n ω)
      (fun n ω => -symmetricConditionalMatrix (ℱ n) μ (Z n) ω)
      (fun θ => 1-Real.exp (-θ)) 1) ℱ μ := by
  apply hTropp (fun n ω => -Z n ω)
    (fun n ω => -symmetricConditionalMatrix (ℱ n) μ (Z n) ω) (fun θ => 1-Real.exp (-θ))
  · exact fun n => (hZ n).neg
  · exact fun n => (symmetric_conditional_measurable (ℱ n) μ (Z n)).neg
  · exact fun n ω => IsSelfAdjoint.neg (h0 n ω).posSemidef.isHermitian
  · exact fun n ω => IsSelfAdjoint.neg (symmetric_conditional_hermitian (ℱ n) μ (Z n) ω)
  · intro θ hθ
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  · intro n θ hθ i j
    simpa only [smul_neg,neg_smul] using normalized_matrix_exponential_integrable μ (Z n)
      ((hZ n).mono (ℱ.le (n+1))).measurable (h0 n) (h1 n) θ hθ.le i j
  · intro n θ hθ
    have hm := normalized_conditional_log_mgf (ℱ n) μ (ℱ.le n) (Z n)
      ((hZ n).mono (ℱ.le (n+1))).measurable (h0 n) (h1 n) θ hθ
    have he := symmetric_conditional_eq (ℱ n) μ (Z n)
      (Eventually.of_forall fun ω => (h0 n ω).posSemidef.isHermitian)
    filter_upwards [hm,he] with ω hm he
    simpa only [smul_neg,neg_smul,he] using hm
  · norm_num

noncomputable def normalizedLowerDeviation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) {d : ℕ} (Z : ℕ → Ω → Mat d)
    (n : ℕ) (ω : Ω) : Mat d :=
  (1-Real.exp (-1)) • (∑ j ∈ Finset.range n, symmetricConditionalMatrix (ℱ j) μ (Z j) ω)
    -(∑ j ∈ Finset.range n, Z j ω)

theorem normalized_trace_process_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) {d : ℕ} (Z : ℕ → Ω → Mat d) :
    troppTraceProcess (fun n ω => -Z n ω)
      (fun n ω => -symmetricConditionalMatrix (ℱ n) μ (Z n) ω)
      (fun θ => 1-Real.exp (-θ)) 1 =
      fun n ω => Matrix.trace (NormedSpace.exp ℝ (normalizedLowerDeviation μ ℱ Z n ω)) := by
  funext n ω
  apply congrArg Matrix.trace
  apply congrArg (NormedSpace.exp ℝ)
  dsimp [troppExponent,normalizedLowerDeviation]
  simp only [one_smul,Finset.sum_neg_distrib,smul_neg,sub_neg_eq_add]
  abel

theorem normalized_time_uniform_matrix_lower {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {d : ℕ}
    (hTropp : TroppLemma21 μ ℱ d) (Z : ℕ → Ω → Mat d)
    (hZ : ∀ n, StronglyMeasurable[ℱ (n+1)] (Z n))
    (h0 : ∀ n ω, 0 ≤ Z n ω) (h1 : ∀ n ω, Z n ω ≤ 1) (R : ℝ) :
    μ[({ω | ∃ n, ¬ (1-Real.exp (-1)) • (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Z j) ω)
      -(∑ j ∈ Finset.range n, Z j ω) ≤ R • (1:Mat d)}.indicator (fun _ => (1:ℝ))) | ℱ 0] ≤ᵐ[μ]
      fun _ => (d:ℝ)*Real.exp (-R) := by
  classical
  have hM (j : ℕ) : Measurable (symmetricConditionalMatrix (ℱ j) μ (Z j)) :=
    ((symmetric_conditional_measurable (ℱ j) μ (Z j)).mono (ℱ.le j)).measurable
  have hZm (j : ℕ) : Measurable (Z j) := ((hZ j).mono (ℱ.le (j+1))).measurable
  have hAm (n : ℕ) : Measurable (normalizedLowerDeviation μ ℱ Z n) := by
    exact ((Finset.measurable_fun_sum _ (fun j _ => hM j)).const_smul (1-Real.exp (-1))).sub
      (Finset.measurable_fun_sum _ (fun j _ => hZm j))
  have hAH (n : ℕ) (ω : Ω) : (normalizedLowerDeviation μ ℱ Z n ω).IsHermitian := by
    have hm : IsSelfAdjoint (∑ j ∈ Finset.range n, symmetricConditionalMatrix (ℱ j) μ (Z j) ω) := by
      change star (∑ j ∈ Finset.range n, symmetricConditionalMatrix (ℱ j) μ (Z j) ω)=_
      rw [star_sum]
      exact Finset.sum_congr rfl (fun j _ => symmetric_conditional_hermitian (ℱ j) μ (Z j) ω)
    have hz : IsSelfAdjoint (∑ j ∈ Finset.range n, Z j ω) := by
      change star (∑ j ∈ Finset.range n, Z j ω)=_
      rw [star_sum]
      exact Finset.sum_congr rfl (fun j _ => (h0 j ω).posSemidef.isHermitian)
    exact IsSelfAdjoint.sub (IsSelfAdjoint.smul (IsSelfAdjoint.all (1-Real.exp (-1))) hm) hz
  have hs := tropp_normalized_supermartingale μ ℱ hTropp Z hZ h0 h1
  rw [normalized_trace_process_eq] at hs
  have hb := matrix_deviation_of_trace_supermartingale μ ℱ (normalizedLowerDeviation μ ℱ Z) hAm hAH
    (by intro ω; simp [normalizedLowerDeviation]) hs R
  have he : ∀ᵐ ω ∂μ, ∀ j, symmetricConditionalMatrix (ℱ j) μ (Z j) ω=conditionalMatrix (ℱ j) μ (Z j) ω :=
    ae_all_iff.mpr (fun j => symmetric_conditional_eq (ℱ j) μ (Z j)
      (Eventually.of_forall fun ω => (h0 j ω).posSemidef.isHermitian))
  have hi : ({ω | ∃ n, ¬ (1-Real.exp (-1)) • (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Z j) ω)
      -(∑ j ∈ Finset.range n, Z j ω) ≤ R • (1:Mat d)}.indicator (fun _ => (1:ℝ))) =ᵐ[μ]
      ({ω | ∃ n, ¬ normalizedLowerDeviation μ ℱ Z n ω ≤ R • (1:Mat d)}.indicator (fun _ => (1:ℝ))) := by
    filter_upwards [he] with ω hω
    change (if (∃ n, ¬ (1-Real.exp (-1)) • (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Z j) ω)
      -(∑ j ∈ Finset.range n, Z j ω) ≤ R • (1:Mat d)) then (1:ℝ) else 0) =
      (if (∃ n, ¬ normalizedLowerDeviation μ ℱ Z n ω ≤ R • (1:Mat d)) then (1:ℝ) else 0)
    simp only [normalizedLowerDeviation,hω]
  exact (condExp_congr_ae hi).le.trans hb

end GramCov
