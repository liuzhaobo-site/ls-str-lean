import Paper.TroppApplication
import Paper.MatrixLowerStatement
import Paper.LiteratureFidelityStopping

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory Filter
open scoped GramCov MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology

theorem matrix_smul_mono {d : ℕ} (A B : Mat d) (a : ℝ) (ha : 0 ≤ a) (hAB : A ≤ B) :
    a • A ≤ a • B := by
  apply Matrix.le_iff.mpr
  simpa only [smul_sub] using (Matrix.le_iff.mp hAB).smul ha

theorem matrix_smul_order_iff {d : ℕ} (A B : Mat d) (a : ℝ) (ha : 0 < a) :
    a • A ≤ a • B ↔ A ≤ B := by
  constructor
  · intro h
    have hh := matrix_smul_mono _ _ a⁻¹ (inv_nonneg.mpr ha.le) h
    simpa only [smul_smul,inv_mul_cancel₀ ha.ne',one_smul] using hh
  · exact matrix_smul_mono A B a ha.le

theorem conditional_matrix_smul {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ} (Z : Ω → Mat d) (a : ℝ) :
    conditionalMatrix m μ (fun ω => a • Z ω) =ᵐ[μ] fun ω => a • conditionalMatrix m μ Z ω := by
  have hh : ∀ᵐ ω ∂μ, ∀ i j, μ[fun ω => a*Z ω i j | m] ω=a*μ[fun ω => Z ω i j | m] ω :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => condExp_smul a (fun ω => Z ω i j) m))
  filter_upwards [hh] with ω hω
  ext i j
  exact hω i j

theorem bounded_time_uniform_matrix_lower {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {d : ℕ}
    (hTropp : NormalizedMatrixLowerBound μ ℱ d) (Z : ℕ → Ω → Mat d)
    (hZ : ∀ n, StronglyMeasurable[ℱ (n+1)] (Z n)) (K : ℝ) (hK : 0 < K)
    (h0 : ∀ n ω, 0 ≤ Z n ω) (h1 : ∀ n ω, Z n ω ≤ K • (1:Mat d)) (R : ℝ) :
    μ[({ω | ∃ n, ¬ (1-Real.exp (-1)) • (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Z j) ω)
      -(∑ j ∈ Finset.range n, Z j ω) ≤ (K*R) • (1:Mat d)}.indicator (fun _ => (1:ℝ))) | ℱ 0] ≤ᵐ[μ]
      fun _ => matrixLowerTail d R := by
  classical
  let Q : ℕ → Ω → Mat d := fun n ω => K⁻¹ • Z n ω
  have hQ0 (n : ℕ) (ω : Ω) : 0 ≤ Q n ω := by
    simpa only [smul_zero] using matrix_smul_mono 0 (Z n ω) K⁻¹ (inv_nonneg.mpr hK.le) (h0 n ω)
  have hQ1 (n : ℕ) (ω : Ω) : Q n ω ≤ 1 := by
    simpa only [smul_smul,inv_mul_cancel₀ hK.ne',one_smul] using
      matrix_smul_mono (Z n ω) (K • (1:Mat d)) K⁻¹ (inv_nonneg.mpr hK.le) (h1 n ω)
  have hbound : μ[({ω | ∃ n, ¬ (1-Real.exp (-1)) •
      (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Q j) ω) -
      (∑ j ∈ Finset.range n, Q j ω) ≤ R • (1 : Mat d)}.indicator
        (fun _ => (1 : ℝ))) | ℱ 0] ≤ᵐ[μ] fun _ => matrixLowerTail d R := by
    by_cases hR : 0 ≤ R
    · simpa only [matrixLowerTail, if_pos hR] using
        hTropp Q (fun n => (hZ n).const_smul K⁻¹) hQ0 hQ1 R hR
    · let Bad : Set Ω := {ω | ∃ n, ¬ (1-Real.exp (-1)) •
          (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Q j) ω) -
          (∑ j ∈ Finset.range n, Q j ω) ≤ R • (1 : Mat d)}
      have hAm (n : ℕ) : Measurable (fun ω => (1-Real.exp (-1)) •
          (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Q j) ω) -
          (∑ j ∈ Finset.range n, Q j ω)) := by
        have hc (j : ℕ) : Measurable (conditionalMatrix (ℱ j) μ (Q j)) := by
          apply measurable_pi_iff.mpr
          intro i
          apply measurable_pi_iff.mpr
          intro k
          exact (stronglyMeasurable_condExp.mono (ℱ.le j)).measurable
        exact ((Finset.measurable_fun_sum _ (fun j _ => hc j)).const_smul
          (1-Real.exp (-1))).sub (Finset.measurable_fun_sum _
            (fun j _ => (((hZ j).const_smul K⁻¹).mono (ℱ.le (j+1))).measurable))
      have hBad : MeasurableSet Bad := by
        have he : Bad = ⋃ n, {ω | ¬ (1-Real.exp (-1)) •
            (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Q j) ω) -
            (∑ j ∈ Finset.range n, Q j ω) ≤ R • (1 : Mat d)} := by
          ext ω
          simp [Bad]
        rw [he]
        exact MeasurableSet.iUnion fun n => matrix_order_failure_measurable _ (hAm n) _
      have hb := condExp_mono (m := ℱ 0)
        ((integrable_const (1 : ℝ)).indicator hBad) (integrable_const (1 : ℝ))
        (ae_of_all μ fun ω => by
          by_cases h : ω ∈ Bad <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h])
      simpa only [matrixLowerTail, if_neg hR, condExp_const (ℱ.le 0)] using hb
  have hCE : ∀ᵐ ω ∂μ, ∀ j, conditionalMatrix (ℱ j) μ (Q j) ω =
      K⁻¹ • conditionalMatrix (ℱ j) μ (Z j) ω :=
    ae_all_iff.mpr (fun j => conditional_matrix_smul (ℱ j) μ (Z j) K⁻¹)
  have hi : ({ω | ∃ n, ¬ (1-Real.exp (-1)) • (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Z j) ω)
      -(∑ j ∈ Finset.range n, Z j ω) ≤ (K*R) • (1:Mat d)}.indicator (fun _ => (1:ℝ))) =ᵐ[μ]
      ({ω | ∃ n, ¬ (1-Real.exp (-1)) • (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Q j) ω)
      -(∑ j ∈ Finset.range n, Q j ω) ≤ R • (1:Mat d)}.indicator (fun _ => (1:ℝ))) := by
    filter_upwards [hCE] with ω hω
    have he (n : ℕ) : (1-Real.exp (-1)) • (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Q j) ω)
      -(∑ j ∈ Finset.range n, Q j ω) = K⁻¹ •
      ((1-Real.exp (-1)) • (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Z j) ω)
      -(∑ j ∈ Finset.range n, Z j ω)) := by
      simp only [hω,Q,← Finset.smul_sum,smul_sub,smul_smul]
      rw [mul_comm (1-Real.exp (-1)) K⁻¹]
    have heR : K⁻¹ • ((K*R) • (1:Mat d)) = R • (1:Mat d) := by
      rw [smul_smul,← mul_assoc,inv_mul_cancel₀ hK.ne',one_mul]
    change (if (∃ n, ¬ (1-Real.exp (-1)) • (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Z j) ω)
      -(∑ j ∈ Finset.range n, Z j ω) ≤ (K*R) • (1:Mat d)) then (1:ℝ) else 0) =
      (if (∃ n, ¬ (1-Real.exp (-1)) • (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Q j) ω)
      -(∑ j ∈ Finset.range n, Q j ω) ≤ R • (1:Mat d)) then (1:ℝ) else 0)
    simp only [he,← heR,matrix_smul_order_iff _ _ K⁻¹ (inv_pos.mpr hK)]
  exact (condExp_congr_ae hi).le.trans hbound

theorem conditional_matrix_measurable {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (hm : m ≤ mΩ) {d : ℕ} (Z : Ω → Mat d) :
    Measurable (conditionalMatrix m μ Z) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  exact (stronglyMeasurable_condExp.mono hm).measurable

theorem bounded_matrix_lower_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {d : ℕ} (hd : 0 < d)
    (hTropp : NormalizedMatrixLowerBound μ ℱ d) (Z : ℕ → Ω → Mat d)
    (hZ : ∀ n, StronglyMeasurable[ℱ (n+1)] (Z n)) (K : ℝ) (hK : 0 < K)
    (h0 : ∀ n ω, 0 ≤ Z n ω) (h1 : ∀ n ω, Z n ω ≤ K • (1:Mat d)) (η : ℝ) (hη : 0 < η) :
    (fun _ => 1-η) ≤ᵐ[μ]
    μ[({ω | ∀ n, (1-Real.exp (-1)) • (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Z j) ω)
      -(∑ j ∈ Finset.range n, Z j ω) ≤ (K*matrixLowerRadius d η) • (1:Mat d)}.indicator (fun _ => (1:ℝ))) | ℱ 0] := by
  classical
  let R := matrixLowerRadius d η
  let A : ℕ → Ω → Mat d := fun n ω =>
    (1-Real.exp (-1)) • (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Z j) ω)
      -(∑ j ∈ Finset.range n, Z j ω)
  let Bad : Set Ω := {ω | ∃ n, ¬ A n ω ≤ (K*R) • (1:Mat d)}
  let Good : Set Ω := {ω | ∀ n, A n ω ≤ (K*R) • (1:Mat d)}
  have hAm (n : ℕ) : Measurable (A n) := by
    dsimp only [A]
    exact ((Finset.measurable_fun_sum (Finset.range n) (fun j _ => conditional_matrix_measurable (ℱ j) μ (ℱ.le j) (Z j))).const_smul (1-Real.exp (-1))).sub
      (Finset.measurable_fun_sum (Finset.range n) (fun j _ => ((hZ j).mono (ℱ.le (j+1))).measurable))
  have hBm : MeasurableSet Bad := by
    have he : Bad = ⋃ n, {ω | ¬ A n ω ≤ (K*R) • (1:Mat d)} := by ext; simp [Bad]
    rw [he]
    exact MeasurableSet.iUnion fun n => matrix_order_failure_measurable (A n) (hAm n) _
  have hBi : Integrable (Bad.indicator (fun _ => (1:ℝ))) μ := (integrable_const 1).indicator hBm
  have hGI : Good.indicator (fun _ => (1:ℝ)) = (fun _ => (1:ℝ))-Bad.indicator (fun _ => (1:ℝ)) := by
    funext ω
    by_cases h : ω ∈ Good
    · have hn : ω ∉ Bad := by simpa only [Good,Bad,Set.mem_setOf_eq,not_exists,not_not] using h
      simp [Set.indicator_of_mem h,Set.indicator_of_notMem hn]
    · have hb : ω ∈ Bad := by simpa only [Good,Bad,Set.mem_setOf_eq,not_forall,not_not] using h
      simp [Set.indicator_of_notMem h,Set.indicator_of_mem hb]
  have hb := bounded_time_uniform_matrix_lower μ ℱ hTropp Z hZ K hK h0 h1 R
  have hR : 0 ≤ R := div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) hη.le
  have hprob : matrixLowerTail d R ≤ η := by
    rw [matrixLowerTail, if_pos hR]
    exact LiteratureFidelity.resolvent_remainder_choice 32 η d (by norm_num) hη
  have hb' := hb.trans (ae_of_all μ fun _ => hprob)
  change μ[Bad.indicator (fun _ => (1:ℝ)) | ℱ 0] ≤ᵐ[μ] (fun _ => η) at hb'
  change (fun _ => 1-η) ≤ᵐ[μ] μ[Good.indicator (fun _ => (1:ℝ)) | ℱ 0]
  rw [hGI]
  filter_upwards [hb',condExp_sub (integrable_const (1:ℝ)) hBi (ℱ 0)] with ω hb hsub
  simp only [condExp_const (ℱ.le 0),Pi.sub_apply] at hsub
  rw [hsub]
  linarith

end GramCov
