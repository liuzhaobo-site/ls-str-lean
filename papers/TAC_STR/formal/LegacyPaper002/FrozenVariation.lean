import LegacyPaper002.FrozenEstimates
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
open Matrix Polynomial Set
namespace Paper002.Moment

theorem frozen_time_differentiable {q : ℕ} (θ : EuclideanSpace ℝ (Fin q))
    (hθ : (parameterPolynomial θ).coeff 0 ≠ 0) (r : ℕ → ℝ) (m : ℤ) :
    DifferentiableAt ℝ (frozenScalarTime r m) θ := by
  by_cases hm : 0 ≤ m
  · have he : frozenScalarTime (q := q) r m=frozenScalar r m.toNat := by
      funext v
      exact if_pos hm
    rw [he]
    exact frozen_scalar_differentiable θ hθ r m.toNat
  · have he : frozenScalarTime (q := q) r m=(fun _ : EuclideanSpace ℝ (Fin q) => (0:ℝ)) := by
      funext v
      exact if_neg hm
    rw [he]
    exact differentiableAt_const _

theorem frozen_scalar_variation {q : ℕ} (θ K : EuclideanSpace ℝ (Fin q))
    (v Γ : ℝ) (r : ℕ → ℝ) (m : ℤ)
    (hθ : ∀ t ∈ Icc (0:ℝ) 1, (parameterPolynomial (θ+t • (v • K))).coeff 0 ≠ 0)
    (hΓ : ∀ t ∈ Ico (0:ℝ) 1, |fderiv ℝ (frozenScalarTime r m) (θ+t • (v • K)) K| ≤ Γ) :
    |frozenScalarTime r m (θ+v • K)-frozenScalarTime r m θ| ≤ Γ*|v| := by
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => frozenScalarTime r m (θ+s • (v • K)))
        (fderiv ℝ (frozenScalarTime r m) (θ+t • (v • K)) (v • K)) t := by
    simpa only [one_smul,Function.comp_apply,id_eq] using
      ((frozen_time_differentiable (θ+t • (v • K)) (hθ t ht) r m).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id t).smul_const (v • K)).const_add θ))
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hd t ht).hasDerivWithinAt)
    (fun t ht => by
      rw [map_smul,Real.norm_eq_abs,smul_eq_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_left (hΓ t ht) (abs_nonneg v)).trans_eq (mul_comm _ _))
  simpa only [zero_smul,one_smul,add_zero,Real.norm_eq_abs] using hh

end Paper002.Moment
