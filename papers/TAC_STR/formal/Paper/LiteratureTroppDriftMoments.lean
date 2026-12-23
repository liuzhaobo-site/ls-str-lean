import Paper.LiteratureTroppSquare

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GramCov.LiteratureTropp
open Matrix RLS MeasureTheory Filter
open scoped GramCov MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology

theorem matrix_product_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (A B : Ω → Mat d)
    (hAi : ∀ i j, Integrable (fun ω => A ω i j) μ)
    (hB : ∀ i j, AEStronglyMeasurable (fun ω => B ω i j) μ)
    (hBb : ∃ K, ∀ ω i j, ‖B ω i j‖ ≤ K) :
    ∀ i j, Integrable (fun ω => (A ω*B ω) i j) μ := by
  obtain ⟨K,hK⟩ := hBb
  intro i j
  simp only [Matrix.mul_apply]
  apply integrable_finset_sum
  intro k _
  simpa only [mul_comm] using (hAi i k).bdd_mul (hB k j) ⟨K,fun ω => hK ω k j⟩

theorem drift_entry_bound {d : ℕ} (M Z : Mat d)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1)
    (c : ℝ) (i j : Fin d) : ‖(c • M-Z) i j‖ ≤ |c|+1 := by
  have hm := matrix_interval_entry_bound M hM0 hM1 i j
  have hz := matrix_interval_entry_bound Z hZ0 hZ1 i j
  change ‖c*M i j-Z i j‖ ≤ _
  calc
    _ ≤ ‖c*M i j‖+‖Z i j‖ := norm_sub_le _ _
    _ = |c| *‖M i j‖+‖Z i j‖ := by rw [norm_mul,Real.norm_eq_abs]
    _ ≤ |c|+1 := by nlinarith [abs_nonneg c]

theorem normalized_drift_conditional_moments {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {d : ℕ} (Z M : Ω → Mat d) (hZ : StronglyMeasurable Z)
    (hM : StronglyMeasurable[m] M)
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ 1)
    (hM0 : ∀ ω, 0 ≤ M ω) (hM1 : ∀ ω, M ω ≤ 1)
    (hCE : conditionalMatrix m μ Z =ᵐ[μ] M) (c : ℝ) :
    (conditionalMatrix m μ (fun ω => c • M ω-Z ω) =ᵐ[μ]
      fun ω => -((1-c) • M ω)) ∧
    ((conditionalMatrix m μ (fun ω => (c • M ω-Z ω)*(c • M ω-Z ω))) ≤ᵐ[μ]
      fun ω => (2*c^2+2) • M ω) ∧
    (∀ i j, Integrable (fun ω => (c • M ω-Z ω) i j) μ) ∧
    (∀ i j, Integrable (fun ω => ((c • M ω-Z ω)*(c • M ω-Z ω)) i j) μ) := by
  let D := fun ω => c • M ω-Z ω
  have hZi := normalized_matrix_entries_integrable μ Z hZ.measurable hZ0 hZ1
  have hMi := normalized_matrix_entries_integrable μ M ((hM.mono hm).measurable) hM0 hM1
  have hMe (i j : Fin d) : StronglyMeasurable[m] (fun ω => M ω i j) := by
    exact (continuous_apply j).comp_stronglyMeasurable ((continuous_apply i).comp_stronglyMeasurable hM)
  have hDi (i j : Fin d) : Integrable (fun ω => D ω i j) μ :=
    ((hMi i j).const_mul c).sub (hZi i j)
  have hDm : StronglyMeasurable D := (hM.mono hm).const_smul c |>.sub hZ
  have hDb : ∃ K, ∀ ω i j, ‖D ω i j‖≤K :=
    ⟨|c|+1,fun ω i j => drift_entry_bound _ _ (hM0 ω) (hM1 ω) (hZ0 ω) (hZ1 ω) c i j⟩
  have hDDe := matrix_product_integrable μ D D hDi
    (fun i j => ((continuous_apply j).comp_stronglyMeasurable ((continuous_apply i).comp_stronglyMeasurable hDm)).aestronglyMeasurable) hDb
  have hlinear : conditionalMatrix m μ D =ᵐ[μ] fun ω => -((1-c) • M ω) := by
    have hall : ∀ᵐ ω ∂μ, ∀ i j,
        μ[fun ω => c*M ω i j-Z ω i j | m] ω=c*M ω i j-μ[fun ω => Z ω i j | m] ω := by
      apply ae_all_iff.mpr
      intro i
      apply ae_all_iff.mpr
      intro j
      filter_upwards [condExp_sub ((hMi i j).const_mul c) (hZi i j) m,
        condExp_smul (μ := μ) c (fun ω => M ω i j) m] with ω hs hsc
      rw [condExp_of_stronglyMeasurable hm (hMe i j) (hMi i j)] at hsc
      change μ[fun ω => c*M ω i j | m] ω=c*M ω i j at hsc
      change μ[fun ω => c*M ω i j-Z ω i j | m] ω = _ at hs
      simpa only [Pi.sub_apply,hsc] using hs
    filter_upwards [hall,hCE] with ω hall hCE
    ext i j
    change μ[fun ω => c*M ω i j-Z ω i j | m] ω=-((1-c)*M ω i j)
    rw [hall i j]
    have he := congrArg (fun A : Mat d => A i j) hCE
    change μ[fun ω => Z ω i j | m] ω=M ω i j at he
    rw [he]
    ring
  have hupper : conditionalMatrix m μ (fun ω => D ω*D ω) ≤ᵐ[μ]
      fun ω => (2*c^2+2) • M ω := by
    let A := fun ω => (2*c^2) • M ω+(2 : ℝ) • Z ω
    have hAi (i j : Fin d) : Integrable (fun ω => A ω i j) μ :=
      ((hMi i j).const_mul (2*c^2)).add ((hZi i j).const_mul 2)
    have hh := conditional_matrix_mono m μ (fun ω => D ω*D ω) A hDDe hAi
      (Eventually.of_forall fun ω => normalized_drift_square_bound _ _ (hM0 ω)
        (hM1 ω) (hZ0 ω) (hZ1 ω) c)
    have hall : ∀ᵐ ω ∂μ, ∀ i j,
        μ[fun ω => (2*c^2)*M ω i j+2*Z ω i j | m] ω=
          (2*c^2)*M ω i j+2*μ[fun ω => Z ω i j | m] ω := by
      apply ae_all_iff.mpr
      intro i
      apply ae_all_iff.mpr
      intro j
      filter_upwards [condExp_add ((hMi i j).const_mul (2*c^2)) ((hZi i j).const_mul 2) m,
        condExp_smul (μ := μ) (2*c^2) (fun ω => M ω i j) m,
        condExp_smul (μ := μ) (2 : ℝ) (fun ω => Z ω i j) m] with ω ha hMsc hZsc
      rw [condExp_of_stronglyMeasurable hm (hMe i j) (hMi i j)] at hMsc
      change μ[fun ω => (2*c^2)*M ω i j | m] ω=(2*c^2)*M ω i j at hMsc
      change μ[fun ω => 2*Z ω i j | m] ω=2*μ[fun ω => Z ω i j | m] ω at hZsc
      change μ[fun ω => (2*c^2)*M ω i j+2*Z ω i j | m] ω = _ at ha
      simpa only [Pi.add_apply,hMsc,hZsc] using ha
    filter_upwards [hh,hall,hCE] with ω hh hall hCE
    convert hh using 1
    ext i j
    change (2*c^2+2)*M ω i j=μ[fun ω => (2*c^2)*M ω i j+2*Z ω i j | m] ω
    rw [hall i j]
    have he := congrArg (fun B : Mat d => B i j) hCE
    change μ[fun ω => Z ω i j | m] ω=M ω i j at he
    rw [he]
    ring
  exact ⟨hlinear,hupper,hDi,hDDe⟩

end GramCov.LiteratureTropp
