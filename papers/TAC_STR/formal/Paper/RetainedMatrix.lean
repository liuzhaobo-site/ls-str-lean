import Paper.BoundedMatrix

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory Filter
open scoped GramCov MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology

noncomputable def retainedMatrices {Ω : Type*} {d : ℕ}
    (E : ℕ → Set Ω) (Z : ℕ → Ω → Mat d) (n : ℕ) : Ω → Mat d := (E n).indicator (Z n)

theorem bounded_matrix_entries_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ} (Z : Ω → Mat d) (hZ : Measurable Z)
    (K : ℝ) (hK : 0 < K) (h0 : ∀ ω, 0 ≤ Z ω) (h1 : ∀ ω, Z ω ≤ K • (1:Mat d))
    (i j : Fin d) : Integrable (fun ω => Z ω i j) μ := by
  let Q : Ω → Mat d := fun ω => K⁻¹ • Z ω
  have hQ0 (ω : Ω) : 0 ≤ Q ω := by
    simpa only [smul_zero] using matrix_smul_mono 0 (Z ω) K⁻¹ (inv_nonneg.mpr hK.le) (h0 ω)
  have hQ1 (ω : Ω) : Q ω ≤ 1 := by
    simpa only [smul_smul,inv_mul_cancel₀ hK.ne',one_smul] using
      matrix_smul_mono (Z ω) (K • (1:Mat d)) K⁻¹ (inv_nonneg.mpr hK.le) (h1 ω)
  have hi := normalized_matrix_entries_integrable μ Q (hZ.const_smul K⁻¹) hQ0 hQ1 i j
  have he : (fun ω => Z ω i j) = fun ω => K*Q ω i j := by
    funext ω
    simp [Q,Matrix.smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hK.ne']
  rw [he]
  exact hi.const_mul K

theorem conditional_matrix_indicator {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ} (Z : Ω → Mat d)
    (hZi : ∀ i j, Integrable (fun ω => Z ω i j) μ) (E : Set Ω) (hE : MeasurableSet[m] E) :
    conditionalMatrix m μ (E.indicator Z) =ᵐ[μ] E.indicator (conditionalMatrix m μ Z) := by
  classical
  have hc (i j : Fin d) : μ[fun ω => (E.indicator Z ω) i j | m] =ᵐ[μ]
      fun ω => (E.indicator (conditionalMatrix m μ Z) ω) i j := by
    have he : (fun ω => (E.indicator Z ω) i j) = E.indicator (fun ω => Z ω i j) := by
      funext ω
      by_cases h : ω ∈ E <;> simp [h]
    rw [he]
    filter_upwards [condExp_indicator (hZi i j) hE] with ω hh
    by_cases h : ω ∈ E <;> simpa [h,conditionalMatrix] using hh
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => hc i j))] with ω hω
  ext i j
  exact hω i j

theorem predictable_retained_matrix_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {d : ℕ}
    (hTropp : NormalizedMatrixLowerBound μ ℱ d) (Z : ℕ → Ω → Mat d)
    (hZ : ∀ n, StronglyMeasurable[ℱ (n+1)] (Z n)) (K : ℝ) (hK : 0 < K)
    (h0 : ∀ n ω, 0 ≤ Z n ω) (h1 : ∀ n ω, Z n ω ≤ K • (1:Mat d))
    (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet[ℱ n] (E n)) (R : ℝ) :
    μ[({ω | ∃ n, ¬ (1-Real.exp (-1)) • (∑ j ∈ Finset.range n,
      (E j).indicator (conditionalMatrix (ℱ j) μ (Z j)) ω)
      -(∑ j ∈ Finset.range n, retainedMatrices E Z j ω) ≤ (K*R) • (1:Mat d)}.indicator (fun _ => (1:ℝ))) | ℱ 0] ≤ᵐ[μ]
      fun _ => matrixLowerTail d R := by
  classical
  have hRi (n : ℕ) : StronglyMeasurable[ℱ (n+1)] (retainedMatrices E Z n) :=
    (hZ n).indicator ((ℱ.mono (Nat.le_succ n)) _ (hE n))
  have hR0 (n : ℕ) (ω : Ω) : 0 ≤ retainedMatrices E Z n ω := by
    by_cases h : ω ∈ E n
    · simpa [retainedMatrices,h] using h0 n ω
    · simp [retainedMatrices,h]
  have hR1 (n : ℕ) (ω : Ω) : retainedMatrices E Z n ω ≤ K • (1:Mat d) := by
    by_cases h : ω ∈ E n
    · simpa [retainedMatrices,h] using h1 n ω
    · simpa [retainedMatrices,h] using ((Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).smul hK.le).nonneg
  have hb := bounded_time_uniform_matrix_lower μ ℱ hTropp (retainedMatrices E Z) hRi K hK hR0 hR1 R
  have he : ∀ᵐ ω ∂μ, ∀ j, conditionalMatrix (ℱ j) μ (retainedMatrices E Z j) ω =
      (E j).indicator (conditionalMatrix (ℱ j) μ (Z j)) ω :=
    ae_all_iff.mpr (fun j => conditional_matrix_indicator (ℱ j) μ (Z j)
      (fun i k => bounded_matrix_entries_integrable μ (Z j) ((hZ j).mono (ℱ.le (j+1))).measurable
        K hK (h0 j) (h1 j) i k) (E j) (hE j))
  have hi : ({ω | ∃ n, ¬ (1-Real.exp (-1)) • (∑ j ∈ Finset.range n,
      (E j).indicator (conditionalMatrix (ℱ j) μ (Z j)) ω)
      -(∑ j ∈ Finset.range n, retainedMatrices E Z j ω) ≤ (K*R) • (1:Mat d)}.indicator (fun _ => (1:ℝ))) =ᵐ[μ]
      ({ω | ∃ n, ¬ (1-Real.exp (-1)) • (∑ j ∈ Finset.range n,
      conditionalMatrix (ℱ j) μ (retainedMatrices E Z j) ω)
      -(∑ j ∈ Finset.range n, retainedMatrices E Z j ω) ≤ (K*R) • (1:Mat d)}.indicator (fun _ => (1:ℝ))) := by
    filter_upwards [he] with ω hω
    change (if (∃ n, ¬ (1-Real.exp (-1)) • (∑ j ∈ Finset.range n,
      (E j).indicator (conditionalMatrix (ℱ j) μ (Z j)) ω)
      -(∑ j ∈ Finset.range n, retainedMatrices E Z j ω) ≤ (K*R) • (1:Mat d)) then (1:ℝ) else 0) =
      (if (∃ n, ¬ (1-Real.exp (-1)) • (∑ j ∈ Finset.range n,
      conditionalMatrix (ℱ j) μ (retainedMatrices E Z j) ω)
      -(∑ j ∈ Finset.range n, retainedMatrices E Z j ω) ≤ (K*R) • (1:Mat d)) then (1:ℝ) else 0)
    simp only [hω]
  exact (condExp_congr_ae hi).le.trans hb

theorem stopped_retained_matrix_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {d : ℕ}
    (hTropp : NormalizedMatrixLowerBound μ ℱ d) (Z : ℕ → Ω → Mat d)
    (hZ : ∀ n, StronglyMeasurable[ℱ (n+1)] (Z n)) (K : ℝ) (hK : 0 < K)
    (h0 : ∀ n ω, 0 ≤ Z n ω) (h1 : ∀ n ω, Z n ω ≤ K • (1:Mat d))
    (τ : Ω → WithTop ℕ) (hτ : ∀ n, MeasurableSet[ℱ n] {ω | (n:WithTop ℕ)<τ ω}) (R : ℝ) :
    μ[({ω | ∃ n, ¬ (1-Real.exp (-1)) • (∑ j ∈ Finset.range n,
      {ω | (j:WithTop ℕ)<τ ω}.indicator (conditionalMatrix (ℱ j) μ (Z j)) ω)
      -(∑ j ∈ Finset.range n, retainedMatrices (fun j => {ω | (j:WithTop ℕ)<τ ω}) Z j ω)
      ≤ (K*R) • (1:Mat d)}.indicator (fun _ => (1:ℝ))) | ℱ 0] ≤ᵐ[μ]
      fun _ => matrixLowerTail d R := by
  exact predictable_retained_matrix_bound μ ℱ hTropp Z hZ K hK h0 h1
    (fun j => {ω | (j:WithTop ℕ)<τ ω}) hτ R

end GramCov
