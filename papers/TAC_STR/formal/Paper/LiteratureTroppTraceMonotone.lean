import Paper.TroppApplication
import Mathlib.Analysis.Convex.Jensen

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace GramCov.LiteratureTropp
open Matrix RLS MeasureTheory Filter
open scoped GramCov MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology

theorem unitary_row_square_sum {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℝ) (i : Fin d) :
    ∑ j, U i j ^ 2 = 1 := by
  have h := congrArg (fun A : Mat d => A i i) (unitary.coe_mul_star_self U)
  simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    star_trivial, Matrix.one_apply_eq, sq] using h

theorem unitary_col_square_sum {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℝ) (j : Fin d) :
    ∑ i, U i j ^ 2 = 1 := by
  have h := congrArg (fun A : Mat d => A j j) (unitary.coe_star_mul_self U)
  simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    star_trivial, Matrix.one_apply_eq, sq] using h

theorem diagonal_unitary_conjugation {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℝ)
    (a : Fin d → ℝ) (i : Fin d) :
    ((U : Mat d) * Matrix.diagonal a * star (U : Mat d)) i i =
      ∑ j, U i j ^ 2 * a j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, star_trivial]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem trace_exp_monotone {d : ℕ} (A B : Mat d)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    Matrix.trace (NormedSpace.exp ℝ A) ≤ Matrix.trace (NormedSpace.exp ℝ B) := by
  let U := hA.eigenvectorUnitary
  let W := star U * hB.eigenvectorUnitary
  have hconj : star (U : Mat d) * A * (U : Mat d) ≤
      star (U : Mat d) * B * (U : Mat d) := by
    change (star (U : Mat d) * B * (U : Mat d) -
      star (U : Mat d) * A * (U : Mat d)).PosSemidef
    simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul] using
      (Matrix.le_iff.mp hAB).conjTranspose_mul_mul_same (U : Mat d)
  have hdiagA : star (U : Mat d) * A * (U : Mat d) = Matrix.diagonal hA.eigenvalues := by
    simpa only [U, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using
      hA.star_mul_self_mul_eq_diagonal
  have hdiagB : star (U : Mat d) * B * (U : Mat d) =
      (W : Mat d) * Matrix.diagonal hB.eigenvalues * star (W : Mat d) := by
    conv_lhs => rw [hB.spectral_theorem]
    simp only [W, Submonoid.coe_mul, unitary.coe_star,
      Matrix.star_mul, star_star, Matrix.mul_assoc, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
  have hbound (i : Fin d) : hA.eigenvalues i ≤ ∑ j, W i j ^ 2 * hB.eigenvalues j := by
    have hi := (Matrix.le_iff.mp hconj).2 (Pi.single i 1)
    rw [hdiagA, hdiagB] at hi
    simpa only [star_trivial, Matrix.mulVec_single_one, single_one_dotProduct,
      Matrix.col_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq, diagonal_unitary_conjugation,
      sub_nonneg] using hi
  rw [trace_matrix_exponential A hA, trace_matrix_exponential B hB]
  calc
    ∑ i, Real.exp (hA.eigenvalues i) ≤
        ∑ i, ∑ j, W i j ^ 2 * Real.exp (hB.eigenvalues j) := by
      apply Finset.sum_le_sum
      intro i _
      apply (Real.exp_le_exp.mpr (hbound i)).trans
      simpa only [smul_eq_mul] using convexOn_exp.map_sum_le
        (t := Finset.univ) (w := fun j => W i j ^ 2) (p := hB.eigenvalues)
        (fun j _ => sq_nonneg _) (unitary_row_square_sum W i) (fun j _ => Set.mem_univ _)
    _ = ∑ j, Real.exp (hB.eigenvalues j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, unitary_col_square_sum W j, one_mul]

end GramCov.LiteratureTropp
