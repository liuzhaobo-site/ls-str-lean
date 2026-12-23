import Paper.FirstExit
import LegacyPaper002.FixedTimeEnergy

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory Filter
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology ENNReal

-- Only the total covariance budget is required, not a per-increment envelope.
theorem matrixmax_whitened_total_budget {d : ℕ} (B : Mat d) (hB : B.PosDef)
    (D : ℕ → Mat d) (N : ℕ) (K : ℝ)
    (hbudget : (∑ j ∈ Finset.range N, D j) ≤ K • B) (i : Fin d) :
    (∑ j ∈ Finset.range N, (Paper002.Moment.inverseSqrt B i) ⬝ᵥ
      (D j *ᵥ Paper002.Moment.inverseSqrt B i)) ≤ K := by
  let row : Vec d := Paper002.Moment.inverseSqrt B i
  have h := (Matrix.le_iff.mp hbudget).2 row
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,Matrix.sum_mulVec,dotProduct_sum] at h
  have he : row ⬝ᵥ (B *ᵥ row)=1 := Paper002.Moment.inverse_sqrt_rows B hB i
  rw [he,mul_one] at h
  linarith

-- This bound is valid for noncommuting information and comparison matrices.
-- In particular, it never assumes that inverse squaring preserves Loewner order.
theorem matrixmax_inverse_score_bound {d : ℕ} (B I : Mat d)
    (hB : B.PosDef) (hI : I.PosDef) (c ell : ℝ) (hc : 0<c) (hell : 0<ell)
    (hIB : c • B≤I) (hBell : ell • (1:Mat d)≤B) (N : Vec d) :
    ‖WithLp.toLp 2 (I⁻¹ *ᵥ N)‖^2 ≤
      (N ⬝ᵥ (B⁻¹ *ᵥ N))/(c*c*ell) := by
  have hquad (x : Vec d) : c*(x ⬝ᵥ (B *ᵥ x))≤x ⬝ᵥ (I *ᵥ x) := by
    have h := (Matrix.le_iff.mp hIB).2 x
    simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,
      dotProduct_smul,smul_eq_mul] at h
    linarith
  have hscore := Paper002.Moment.inverse_energy_comparison B I hB hI c hc hquad N
  let u : Vec d := I⁻¹ *ᵥ N
  have hBnorm : ell*(u ⬝ᵥ u)≤u ⬝ᵥ (B *ᵥ u) := by
    have h := (Matrix.le_iff.mp hBell).2 u
    simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_smul,smul_eq_mul] at h
    linarith
  have hIu : I *ᵥ u=N := inverse_action I N hI
  have hlower := hquad u
  rw [hIu,dotProduct_comm u N] at hlower
  have he : ‖WithLp.toLp 2 u‖^2=u ⬝ᵥ u := by
    have hh := euclidean_inner_action (1:Mat d) u
    rw [euclidean_operator_one,ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq,
      Matrix.one_mulVec] at hh
    exact hh
  have hp : (c*c*ell)*‖WithLp.toLp 2 u‖^2≤N ⬝ᵥ (B⁻¹ *ᵥ N) := by
    rw [he]
    have hb := mul_le_mul_of_nonneg_left hBnorm hc.le
    have hh := mul_le_mul_of_nonneg_left ((hb.trans hlower).trans hscore) hc.le
    simp only [← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul] at hh
    nlinarith [hh]
  apply (le_div_iff₀ (mul_pos (mul_pos hc hc) hell)).mpr
  simpa only [u,mul_comm] using hp

end GramCov
