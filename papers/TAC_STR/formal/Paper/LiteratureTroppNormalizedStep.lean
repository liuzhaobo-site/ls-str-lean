import Paper.LiteratureTroppConditionalStep
import Paper.LiteratureTroppDriftMoments
import Paper.LiteratureMatrixConstants

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GramCov.LiteratureTropp
open Matrix RLS MeasureTheory Filter
open scoped GramCov MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology

theorem normalized_drift_trace_step {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {d : ℕ} (P Q Z M : Ω → Mat d) (c κ : ℝ) (hκ : 0 ≤ κ)
    (hscale : κ*(2*c^2+2) ≤ 1-c)
    (hP : StronglyMeasurable[m] P) (hQ : StronglyMeasurable Q)
    (hZ : StronglyMeasurable Z) (hM : StronglyMeasurable[m] M)
    (hP0 : ∀ ω, 0 ≤ P ω) (hP1 : ∀ ω, P ω ≤ 1)
    (hQ0 : ∀ ω, 0 ≤ Q ω) (hQ1 : ∀ ω, Q ω ≤ 1)
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ 1)
    (hM0 : ∀ ω, 0 ≤ M ω) (hM1 : ∀ ω, M ω ≤ 1)
    (hCE : conditionalMatrix m μ Z =ᵐ[μ] M)
    (hstep : ∀ ω, Q ω ≤ P ω+P ω*(c • M ω-Z ω)*P ω+
      κ • (P ω*((c • M ω-Z ω)*(c • M ω-Z ω))*P ω)) :
    μ[fun ω => Matrix.trace (Q ω) | m] ≤ᵐ[μ] fun ω => Matrix.trace (P ω) := by
  let D := fun ω => c • M ω-Z ω
  have hPi := normalized_matrix_entries_integrable μ P ((hP.mono hm).measurable) hP0 hP1
  have hQi := normalized_matrix_entries_integrable μ Q hQ.measurable hQ0 hQ1
  have hPe (i j : Fin d) : StronglyMeasurable[m] (fun ω => P ω i j) :=
    (continuous_apply j).comp_stronglyMeasurable ((continuous_apply i).comp_stronglyMeasurable hP)
  have hPae (i j : Fin d) : AEStronglyMeasurable (fun ω => P ω i j) μ :=
    ((hPe i j).mono hm).aestronglyMeasurable
  have hPb : ∃ K, ∀ ω i j, ‖P ω i j‖≤K :=
    ⟨1,fun ω i j => matrix_interval_entry_bound _ (hP0 ω) (hP1 ω) i j⟩
  have hDm : StronglyMeasurable D := (hM.mono hm).const_smul c |>.sub hZ
  have hDae (i j : Fin d) : AEStronglyMeasurable (fun ω => D ω i j) μ :=
    ((continuous_apply j).comp_stronglyMeasurable ((continuous_apply i).comp_stronglyMeasurable hDm)).aestronglyMeasurable
  have hDb : ∃ K, ∀ ω i j, ‖D ω i j‖≤K :=
    ⟨|c|+1,fun ω i j => drift_entry_bound _ _ (hM0 ω) (hM1 ω) (hZ0 ω) (hZ1 ω) c i j⟩
  obtain ⟨hmean,hsecond,hDi,hDDi⟩ :=
    normalized_drift_conditional_moments m μ hm Z M hZ hM hZ0 hZ1 hM0 hM1 hCE c
  have hPD := matrix_product_integrable μ P D hPi hDae hDb
  have hPDP := matrix_product_integrable μ (fun ω => P ω*D ω) P hPD hPae hPb
  have hPDD := matrix_product_integrable μ (fun ω => P ω*D ω) D hPD hDae hDb
  have hPDDP := matrix_product_integrable μ (fun ω => (P ω*D ω)*D ω) P hPDD hPae hPb
  have hPt : Integrable (fun ω => Matrix.trace (P ω)) μ :=
    integrable_finset_sum _ (fun i _ => hPi i i)
  have hQt : Integrable (fun ω => Matrix.trace (Q ω)) μ :=
    integrable_finset_sum _ (fun i _ => hQi i i)
  have hPDPt : Integrable (fun ω => Matrix.trace (P ω*D ω*P ω)) μ :=
    integrable_finset_sum _ (fun i _ => hPDP i i)
  have hPDDPt : Integrable (fun ω => Matrix.trace (P ω*(D ω*D ω)*P ω)) μ := by
    simpa only [Matrix.mul_assoc] using integrable_finset_sum Finset.univ (fun i _ => hPDDP i i)
  exact conditional_trace_step m μ hm P Q D M (1-c) (2*c^2+2) κ hκ hscale
    hPe (fun ω => (hP0 ω).posSemidef.isHermitian) hM0
    hPt hQt hDi hDDi hPDPt hPDDPt hmean hsecond (Eventually.of_forall hstep)

theorem normalized_resolvent_trace_step {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {d : ℕ} (B Bnext Z M : Ω → Mat d)
    (hP : StronglyMeasurable[m] (fun ω => (B ω)⁻¹))
    (hQ : StronglyMeasurable (fun ω => (Bnext ω)⁻¹))
    (hZ : StronglyMeasurable Z) (hM : StronglyMeasurable[m] M)
    (hB : ∀ ω, (31 : ℝ) • (1 : Mat d) ≤ B ω)
    (hBn : ∀ ω, (31 : ℝ) • (1 : Mat d) ≤ Bnext ω)
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ 1)
    (hM0 : ∀ ω, 0 ≤ M ω) (hM1 : ∀ ω, M ω ≤ 1)
    (hCE : conditionalMatrix m μ Z =ᵐ[μ] M)
    (hnext : ∀ ω, Bnext ω=B ω-((1-Real.exp (-1)) • M ω-Z ω)) :
    μ[fun ω => Matrix.trace ((Bnext ω)⁻¹) | m] ≤ᵐ[μ]
      fun ω => Matrix.trace ((B ω)⁻¹) := by
  let c : ℝ := 1-Real.exp (-1)
  have hBpos (ω : Ω) : (B ω).PosDef :=
    matrix_positive_of_scalar_lower _ 31 (by norm_num) (hB ω)
  have hBnPos (ω : Ω) : (Bnext ω).PosDef :=
    matrix_positive_of_scalar_lower _ 31 (by norm_num) (hBn ω)
  have hI : ((31 : ℝ)⁻¹) • (1 : Mat d) ≤ 1 := by
    apply Matrix.le_iff.mpr
    have hh : ((1-(31 : ℝ)⁻¹) • (1 : Mat d)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by norm_num)
    simpa only [sub_smul,one_smul] using hh
  have hPi (ω : Ω) : (B ω)⁻¹ ≤ (1 : Mat d) :=
    (inverse_of_scalar_lower _ 31 (by norm_num) (hB ω)).trans hI
  have hQi (ω : Ω) : (Bnext ω)⁻¹ ≤ (1 : Mat d) :=
    (inverse_of_scalar_lower _ 31 (by norm_num) (hBn ω)).trans hI
  have hscale : ((31 : ℝ)⁻¹)*(2*c^2+2) ≤ 1-c := by
    simpa only [c,sub_sub_cancel,one_div] using inverse_remainder_absorbed
  apply normalized_drift_trace_step m μ hm (fun ω => (B ω)⁻¹)
    (fun ω => (Bnext ω)⁻¹) Z M c (31 : ℝ)⁻¹ (by norm_num) hscale
    hP hQ hZ hM (fun ω => (hBpos ω).inv.posSemidef.nonneg) hPi
    (fun ω => (hBnPos ω).inv.posSemidef.nonneg) hQi hZ0 hZ1 hM0 hM1 hCE
  intro ω
  have hD : (c • M ω-Z ω).IsHermitian :=
    IsSelfAdjoint.sub (IsSelfAdjoint.smul (IsSelfAdjoint.all c)
      (hM0 ω).posSemidef.isHermitian) (hZ0 ω).posSemidef.isHermitian
  have hBD : (B ω-(c • M ω-Z ω)).PosDef := by
    rw [← hnext ω]
    exact hBnPos ω
  have hκ : (B ω-(c • M ω-Z ω))⁻¹ ≤ (31 : ℝ)⁻¹ • (1 : Mat d) := by
    rw [← hnext ω]
    exact inverse_of_scalar_lower _ 31 (by norm_num) (hBn ω)
  rw [hnext ω]
  exact resolvent_order_bound (B ω) (c • M ω-Z ω)
    (31 : ℝ)⁻¹ (hBpos ω) hD hBD hκ

end GramCov.LiteratureTropp
