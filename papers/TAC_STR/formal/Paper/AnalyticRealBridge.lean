import Paper.EuclideanOperator
import Paper.CrossEnergy

set_option autoImplicit false
namespace GramCov
open Matrix MeasureTheory
open scoped BigOperators

theorem real_matrix_inverse_complexification {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℝ) (hW : IsUnit W.det) :
    (W.map (algebraMap ℝ ℂ))⁻¹ = (W⁻¹).map (algebraMap ℝ ℂ) := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv W hW]
  exact map_one (algebraMap ℝ ℂ).mapMatrix

theorem real_operator_norm_of_entries {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hA : ∀ i j, |A i j| ≤ K) :
    ‖euclideanOperator A‖ ≤ Real.sqrt ((m:ℝ)*(d:ℝ))*K := by
  apply (euclideanOperator A).opNorm_le_bound (mul_nonneg (Real.sqrt_nonneg _) hK)
  intro x
  have hsum : (∑ i, ∑ j, A i j^2) ≤ (m:ℝ)*(d:ℝ)*K^2 := by
    calc
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin d, K^2 := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        have hh := pow_le_pow_left₀ (abs_nonneg (A i j)) (hA i j) 2
        simpa only [sq_abs] using hh
      _ = _ := by simp [mul_assoc]
  have he := matrix_vector_energy_bound A (WithLp.ofLp x)
  have hnorm : ‖euclideanOperator A x‖^2 = ∑ i, (A *ᵥ WithLp.ofLp x) i^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have hx : ‖x‖^2 = ∑ j, WithLp.ofLp x j^2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rfl
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) (norm_nonneg _))).mp
  calc
    _ ≤ (m:ℝ)*(d:ℝ)*K^2*‖x‖^2 := by
      rw [hnorm, hx]
      exact he.trans (mul_le_mul_of_nonneg_right hsum (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ)*(d:ℝ))]

theorem analytic_real_regression_norm_bound {m d : ℕ} {Ω : Type*} [Nonempty Ω]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (z : Ω → ℂ)
    (hzm : Measurable z) (hz : ∀ x, ‖z x‖ ≤ 1) (T : Fin m → ℂ → ℂ)
    (R r B : ℝ) (hr : 1 < r) (hrR : r < R)
    (hT : ∀ s, DifferentiableOn ℂ (T s) (Metric.ball 0 R))
    (hB : 0 ≤ B) (hTB : ∀ s ζ, ζ ∈ Metric.sphere (0:ℂ) r → ‖T s ζ‖ ≤ B)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) (C₀ : Matrix (Fin m) (Fin d) ℝ)
    (hW₀ : IsUnit W₀.det)
    (hmapW : W₀.map (algebraMap ℝ ℂ) = measuredGram μ z)
    (hmapC : C₀.map (algebraMap ℝ ℂ) = measuredCross μ z T) :
    ‖euclideanOperator (C₀*W₀⁻¹)‖ ≤ Real.sqrt ((m:ℝ)*(d:ℝ)) *
      (r * (B * ((((d+1:ℕ):ℝ)*r^d*2^d)/(r-1)^d))) := by
  have hi := real_matrix_inverse_complexification W₀ hW₀
  have hunit : IsUnit (W₀.map (algebraMap ℝ ℂ)).det := by
    have hp : W₀.map (algebraMap ℝ ℂ) * (W₀.map (algebraMap ℝ ℂ))⁻¹ = 1 := by
      rw [hi, ← Matrix.map_mul, Matrix.mul_nonsing_inv W₀ hW₀]
      exact map_one (algebraMap ℝ ℂ).mapMatrix
    exact Matrix.isUnit_det_of_right_inverse hp
  have hK : 0 ≤ r * (B * ((((d+1:ℕ):ℝ)*r^d*2^d)/(r-1)^d)) := by
    have hr0 : 0 ≤ r := by linarith
    have hs0 : 0 ≤ r-1 := by linarith
    positivity
  apply real_operator_norm_of_entries _ _ hK
  intro i j
  have hdet : (measuredGram (d:=d) μ z).det ≠ 0 := by rw [← hmapW]; exact hunit.ne_zero
  have hb := analytic_measure_cross_entry_bound μ z hzm hz T R r hr hrR hT B hB hTB hdet i j
  rw [← hmapC, ← hmapW, hi, ← Matrix.map_mul] at hb
  change ‖(((C₀*W₀⁻¹) i j:ℝ):ℂ)‖ ≤ _ at hb
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hb

end GramCov
