import Paper.WeightedRegression
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
namespace GramCov
open MeasureTheory Set Filter Matrix
open scoped Topology BigOperators

theorem integral_mem_closed_of_finite_positive_sums {Ω : Type*} {E : Type} [Nonempty Ω]
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Ω → E) (hF : Measurable F)
    (hFi : Integrable F μ) (C : Set E) (hC : IsClosed C)
    (hcomb : ∀ (α : Type) [Fintype α] (z : α → Ω) (a : α → ℝ),
      (∀ i, 0 ≤ a i) → ∑ i, a i • F (z i) ∈ C) :
    (∫ x, F x ∂μ) ∈ C := by
  classical
  let x0 : Ω := Classical.choice inferInstance
  have hx0 : F x0 ∈ range F := mem_range_self x0
  let G := SimpleFunc.approxOn F hF (range F) (F x0) hx0
  have ht : Tendsto (fun n => (G n).integral μ) atTop (𝓝 (∫ x, F x ∂μ)) :=
    tendsto_integral_approxOn_of_measurable hFi hF
      (Eventually.of_forall (fun x => subset_closure (mem_range_self x))) hx0 (integrable_const _)
  apply hC.mem_of_tendsto ht
  apply Eventually.of_forall
  intro n
  have hg : ∀ v : (G n).range, ∃ x, F x = (v:E) := by
    intro v
    obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp v.property
    have hh := SimpleFunc.approxOn_mem hF hx0 n x
    rw [hx] at hh
    exact hh
  choose z hz using hg
  have hh := hcomb ((G n).range) z (fun v => μ.real ((G n) ⁻¹' {(v:E)}))
    (fun _ => ENNReal.toReal_nonneg)
  rw [SimpleFunc.integral_eq]
  simp only [hz] at hh
  convert hh using 1
  exact (Finset.sum_coe_sort (G n).range (fun v => μ.real ((G n) ⁻¹' {v}) • v)).symm

abbrev RegressionMoments (d : ℕ) := (Fin d × Fin d ⊕ Fin d) → ℂ

def regressionMoment (d : ℕ) (T : ℂ → ℂ) (z : ℂ) : RegressionMoments d :=
  fun t => match t with
    | Sum.inl (i,j) => star (z^(i:ℕ)) * z^(j:ℕ)
    | Sum.inr i => star (z^(i:ℕ)) * T z

def momentGram {d : ℕ} (m : RegressionMoments d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => m (Sum.inl (i,j))

def momentRHS {d : ℕ} (m : RegressionMoments d) : Fin d → ℂ := fun i => m (Sum.inr i)

theorem regression_moment_gram_sum {d : ℕ} {α : Type*} [Fintype α]
    (z : α → ℂ) (a : α → ℝ) (T : ℂ → ℂ) :
    momentGram (∑ i, a i • regressionMoment d T (z i)) =
      weightedAdjoint (powerDesign z d) a * powerDesign z d := by
  ext i j
  simp [momentGram, regressionMoment, weightedAdjoint, powerDesign, Matrix.mul_apply,
    Finset.sum_apply, mul_assoc]

theorem regression_moment_rhs_sum {d : ℕ} {α : Type*} [Fintype α]
    (z : α → ℂ) (a : α → ℝ) (T : ℂ → ℂ) :
    momentRHS (∑ i, a i • regressionMoment d T (z i)) =
      weightedAdjoint (powerDesign z d) a *ᵥ (T ∘ z) := by
  ext i
  simp [momentRHS, regressionMoment, weightedAdjoint, powerDesign, Matrix.mulVec, dotProduct,
    Finset.sum_apply, mul_assoc]

theorem moment_cramer_bound_closed (d : ℕ) (j : Fin d) (K : ℝ) :
    IsClosed {m : RegressionMoments d |
      ‖((momentGram m).updateCol j (momentRHS m)).det‖ ≤ K*‖(momentGram m).det‖} := by
  have hG : Continuous (momentGram (d:=d)) :=
    continuous_pi (fun i => continuous_pi (fun j => continuous_apply _))
  have hR : Continuous (momentRHS (d:=d)) := continuous_pi (fun i => continuous_apply _)
  exact isClosed_le ((hG.matrix_updateCol j hR).matrix_det.norm)
    (continuous_const.mul hG.matrix_det.norm)

theorem measure_analytic_cramer_bound {d : ℕ} {Ω : Type*} [Nonempty Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (z : Ω → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1)
    (T : ℂ → ℂ) (R r : ℝ) (hr : 1 < r) (hrR : r < R)
    (hT : DifferentiableOn ℂ T (Metric.ball 0 R))
    (B : ℝ) (hB : 0 ≤ B) (hTB : ∀ ζ ∈ Metric.sphere (0:ℂ) r, ‖T ζ‖ ≤ B)
    (hM : Measurable (fun x => regressionMoment d T (z x)))
    (hMi : Integrable (fun x => regressionMoment d T (z x)) μ) (j : Fin d) :
    ‖((momentGram (∫ x, regressionMoment d T (z x) ∂μ)).updateCol j
      (momentRHS (∫ x, regressionMoment d T (z x) ∂μ))).det‖ ≤
        (r * (B * ((((d+1:ℕ):ℝ) * r^d * 2^d) / (r-1)^d))) *
          ‖(momentGram (∫ x, regressionMoment d T (z x) ∂μ)).det‖ := by
  apply integral_mem_closed_of_finite_positive_sums μ (fun x => regressionMoment d T (z x)) hM hMi
    _ (moment_cramer_bound_closed d j _)
  intro α _ y a ha
  change ‖((momentGram (∑ i, a i • regressionMoment d T (z (y i)))).updateCol j
    (momentRHS (∑ i, a i • regressionMoment d T (z (y i))))).det‖ ≤ _
  rw [regression_moment_gram_sum, regression_moment_rhs_sum]
  exact atomic_analytic_cramer_bound (z ∘ y) (fun i => hz (y i)) a ha T R r hr hrR hT B hB hTB j

theorem regression_moment_regularity {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (z : Ω → ℂ) (hzm : Measurable z)
    (hz : ∀ x, ‖z x‖ ≤ 1) (T : ℂ → ℂ)
    (hT : ContinuousOn T (Metric.closedBall 0 1)) :
    Measurable (fun x => regressionMoment d T (z x)) ∧
      Integrable (fun x => regressionMoment d T (z x)) μ := by
  classical
  have hc : ContinuousOn (regressionMoment d T) (Metric.closedBall 0 1) := by
    apply continuousOn_pi.mpr
    intro k
    cases k with
    | inl ij =>
      exact ((continuousOn_id.pow (ij.1:ℕ)).star).mul (continuousOn_id.pow (ij.2:ℕ))
    | inr i => exact ((continuousOn_id.pow (i:ℕ)).star).mul hT
  have hzmem : ∀ x, z x ∈ Metric.closedBall (0:ℂ) 1 := by
    intro x
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz x
  have hm0 := hc.measurable_piecewise (g := fun _ => 0) continuousOn_const
    Metric.isClosed_closedBall.measurableSet
  have heq : (fun x => (Metric.closedBall (0:ℂ) 1).piecewise (regressionMoment d T)
      (fun _ => 0) (z x)) = (fun x => regressionMoment d T (z x)) := by
    funext x
    simp only [Set.piecewise, hzmem x, ↓reduceIte]
  have hm : Measurable (fun x => regressionMoment d T (z x)) := by
    rw [← heq]
    exact hm0.comp hzm
  refine ⟨hm, ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hc
  apply (integrable_const C).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall (fun x => hC (z x) (hzmem x))

theorem analytic_regression_measure_bound {d : ℕ} {Ω : Type*} [Nonempty Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (z : Ω → ℂ) (hzm : Measurable z)
    (hz : ∀ x, ‖z x‖ ≤ 1) (T : ℂ → ℂ) (R r : ℝ) (hr : 1 < r) (hrR : r < R)
    (hT : DifferentiableOn ℂ T (Metric.ball 0 R))
    (B : ℝ) (hB : 0 ≤ B) (hTB : ∀ ζ ∈ Metric.sphere (0:ℂ) r, ‖T ζ‖ ≤ B)
    (hW : (momentGram (∫ x, regressionMoment d T (z x) ∂μ)).det ≠ 0) (j : Fin d) :
    ‖((momentGram (∫ x, regressionMoment d T (z x) ∂μ))⁻¹ *ᵥ
      momentRHS (∫ x, regressionMoment d T (z x) ∂μ)) j‖ ≤
        r * (B * ((((d+1:ℕ):ℝ) * r^d * 2^d) / (r-1)^d)) := by
  obtain ⟨hm, hmi⟩ := regression_moment_regularity μ z hzm hz T
    (hT.continuousOn.mono (Metric.closedBall_subset_ball (lt_trans hr hrR)))
  have hb := measure_analytic_cramer_bound μ z hz T R r hr hrR hT B hB hTB hm hmi j
  have hc0 := congrArg (fun v => v j)
    (Matrix.det_smul_inv_mulVec_eq_cramer (momentGram (∫ x, regressionMoment d T (z x) ∂μ))
      (momentRHS (∫ x, regressionMoment d T (z x) ∂μ)) (isUnit_iff_ne_zero.mpr hW))
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at hc0
  rw [← hc0, norm_mul] at hb
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hW)).mp
    (by simpa only [mul_comm] using hb)

noncomputable def measuredGram {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (z : Ω → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => ∫ x, z x^(i:ℕ) * star (z x^(j:ℕ)) ∂μ

noncomputable def measuredCross {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (z : Ω → ℂ) (T : Fin m → ℂ → ℂ) : Matrix (Fin m) (Fin d) ℂ :=
  fun s j => ∫ x, T s (z x) * star (z x^(j:ℕ)) ∂μ

theorem regression_integral_gram {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (z : Ω → ℂ) (T : ℂ → ℂ)
    (hi : Integrable (fun x => regressionMoment d T (z x)) μ) :
    momentGram (∫ x, regressionMoment d T (z x) ∂μ) = (measuredGram μ z)ᵀ := by
  ext i j
  change (∫ x, regressionMoment d T (z x) ∂μ) (Sum.inl (i,j)) = _
  rw [MeasureTheory.eval_integral (fun k => hi.eval k)]
  change (∫ x, star (z x^(i:ℕ))*z x^(j:ℕ) ∂μ) = ∫ x, z x^(j:ℕ)*star (z x^(i:ℕ)) ∂μ
  congr 1
  funext x
  ring

theorem regression_integral_rhs {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (z : Ω → ℂ) (T : Fin m → ℂ → ℂ) (s : Fin m)
    (hi : Integrable (fun x => regressionMoment d (T s) (z x)) μ) :
    momentRHS (∫ x, regressionMoment d (T s) (z x) ∂μ) = measuredCross μ z T s := by
  ext i
  change (∫ x, regressionMoment d (T s) (z x) ∂μ) (Sum.inr i) = _
  rw [MeasureTheory.eval_integral (fun k => hi.eval k)]
  change (∫ x, star (z x^(i:ℕ))*T s (z x) ∂μ) = ∫ x, T s (z x)*star (z x^(i:ℕ)) ∂μ
  congr 1
  funext x
  ring

theorem analytic_measure_cross_entry_bound {d m : ℕ} {Ω : Type*} [Nonempty Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (z : Ω → ℂ) (hzm : Measurable z)
    (hz : ∀ x, ‖z x‖ ≤ 1) (T : Fin m → ℂ → ℂ) (R r : ℝ) (hr : 1 < r) (hrR : r < R)
    (hT : ∀ s, DifferentiableOn ℂ (T s) (Metric.ball 0 R))
    (B : ℝ) (hB : 0 ≤ B) (hTB : ∀ s ζ, ζ ∈ Metric.sphere (0:ℂ) r → ‖T s ζ‖ ≤ B)
    (hW : (measuredGram (d:=d) μ z).det ≠ 0) (s : Fin m) (j : Fin d) :
    ‖(measuredCross (d:=d) μ z T * (measuredGram (d:=d) μ z)⁻¹) s j‖ ≤
      r * (B * ((((d+1:ℕ):ℝ) * r^d * 2^d) / (r-1)^d)) := by
  obtain ⟨hm, hmi⟩ := regression_moment_regularity (d:=d) μ z hzm hz (T s)
    ((hT s).continuousOn.mono (Metric.closedBall_subset_ball (lt_trans hr hrR)))
  have hG := regression_integral_gram μ z (T s) hmi
  have hR := regression_integral_rhs μ z T s hmi
  have hw : (momentGram (∫ x, regressionMoment d (T s) (z x) ∂μ)).det ≠ 0 := by
    rw [hG, Matrix.det_transpose]
    exact hW
  have hb := analytic_regression_measure_bound μ z hzm hz (T s) R r hr hrR (hT s)
    B hB (hTB s) hw j
  rw [hG, hR, ← Matrix.transpose_nonsing_inv, Matrix.mulVec_transpose] at hb
  exact hb

theorem complex_matrix_energy_bound {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ)
    (x : Fin b → ℂ) :
    (∑ i, ‖(A *ᵥ x) i‖^2) ≤ (∑ i, ∑ j, ‖A i j‖^2) * ∑ j, ‖x j‖^2 := by
  calc
    _ ≤ ∑ i, (∑ j, ‖A i j‖^2) * ∑ j, ‖x j‖^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hn : ‖(A *ᵥ x) i‖ ≤ ∑ j, ‖A i j‖ * ‖x j‖ := by
        simpa only [Matrix.mulVec, dotProduct, norm_mul] using
          (norm_sum_le (Finset.univ) (fun j => A i j * x j))
      have hsq : ‖(A *ᵥ x) i‖^2 ≤ (∑ j, ‖A i j‖*‖x j‖)^2 := by
        nlinarith [norm_nonneg ((A *ᵥ x) i),
          Finset.sum_nonneg (s:=Finset.univ) (fun j _ => mul_nonneg (norm_nonneg (A i j)) (norm_nonneg (x j)))]
      exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖x j‖))
    _ = _ := by rw [Finset.sum_mul]

theorem matrix_energy_of_entry_bound {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ)
    (K : ℝ) (hA : ∀ i j, ‖A i j‖ ≤ K) (x : Fin b → ℂ) :
    (∑ i, ‖(A *ᵥ x) i‖^2) ≤ ((a:ℝ)*(b:ℝ)*K^2) * ∑ j, ‖x j‖^2 := by
  have hs : (∑ i, ∑ j, ‖A i j‖^2) ≤ (a:ℝ)*(b:ℝ)*K^2 := by
    calc
      _ ≤ ∑ _i : Fin a, ∑ _j : Fin b, K^2 := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        exact pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2
      _ = _ := by simp [mul_assoc]
  exact (complex_matrix_energy_bound A x).trans
    (mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

theorem analytic_measure_cross_energy_bound {d m : ℕ} {Ω : Type*} [Nonempty Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (z : Ω → ℂ) (hzm : Measurable z)
    (hz : ∀ x, ‖z x‖ ≤ 1) (T : Fin m → ℂ → ℂ) (R r : ℝ) (hr : 1 < r) (hrR : r < R)
    (hT : ∀ s, DifferentiableOn ℂ (T s) (Metric.ball 0 R))
    (B : ℝ) (hB : 0 ≤ B) (hTB : ∀ s ζ, ζ ∈ Metric.sphere (0:ℂ) r → ‖T s ζ‖ ≤ B)
    (hW : (measuredGram (d:=d) μ z).det ≠ 0) (x : Fin d → ℂ) :
    (∑ s, ‖((measuredCross (d:=d) μ z T * (measuredGram (d:=d) μ z)⁻¹) *ᵥ x) s‖^2) ≤
      ((m:ℝ)*(d:ℝ)*(r * (B * ((((d+1:ℕ):ℝ) * r^d * 2^d) / (r-1)^d)))^2) *
        ∑ j, ‖x j‖^2 := by
  exact matrix_energy_of_entry_bound _ _
    (analytic_measure_cross_entry_bound μ z hzm hz T R r hr hrR hT B hB hTB hW) x

end GramCov
