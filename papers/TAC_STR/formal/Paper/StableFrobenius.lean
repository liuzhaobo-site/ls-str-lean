import Paper.EuclideanOperator
import Paper.GramCovariance

set_option autoImplicit false
open Matrix Finset
open scoped BigOperators
namespace GramCov.StableEstimates

noncomputable def matrixEuclidean {b d : ℕ} (A : Matrix (Fin b) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin b × Fin d) := WithLp.toLp 2 (fun ij=>A ij.1 ij.2)

theorem matrix_euclidean_square {b d : ℕ} (A : Matrix (Fin b) (Fin d) ℝ) :
    ‖matrixEuclidean A‖^2=∑r,∑i,A r i^2 := by
  simp only [matrixEuclidean,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Real.norm_eq_abs,sq_abs]
  rfl

theorem outer_frobenius_norm {b d : ℕ} (h : Fin b→ℝ) (v : Fin d→ℝ) :
    ‖matrixEuclidean (vecMulVec h v)‖=‖WithLp.toLp 2 h‖*‖WithLp.toLp 2 v‖ := by
  have he : ‖matrixEuclidean (vecMulVec h v)‖^2=
      (‖WithLp.toLp 2 h‖*‖WithLp.toLp 2 v‖)^2 := by
    rw [matrix_euclidean_square,mul_pow]
    simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,Matrix.vecMulVec_apply,mul_pow]
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro r hr
    rw [Finset.mul_sum]
    rfl
  nlinarith [norm_nonneg (matrixEuclidean (vecMulVec h v)),
    mul_nonneg (norm_nonneg (WithLp.toLp 2 h)) (norm_nonneg (WithLp.toLp 2 v))]

theorem weighted_norm_square {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    (A : ι→E) (h v : ι→ℝ) (hh : ∀i∈s,0≤h i)
    (hA : ∀i∈s,‖A i‖≤h i*v i) :
    ‖∑i∈s,A i‖^2≤(∑i∈s,h i)*(∑i∈s,h i*v i^2) := by
  have hsum : ‖∑i∈s,A i‖≤∑i∈s,h i*v i :=
    (norm_sum_le _ _).trans (sum_le_sum hA)
  have hcs : (∑i∈s,h i*v i)^2≤(∑i∈s,h i)*(∑i∈s,h i*v i^2) := by
    apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · exact hh
    · intro i hi;exact mul_nonneg (hh i hi) (sq_nonneg _)
    · intro i hi;ring
  exact (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans hcs

-- main.tex440–444: weighted Cauchy–Schwarz with true Euclidean impulse norms.
theorem finite_outer_frobenius_square {ι : Type*} (s : Finset ι) {b d : ℕ}
    (h : ι→Fin b→ℝ) (v : ι→Fin d→ℝ) :
    ‖matrixEuclidean (∑a∈s,vecMulVec (h a) (v a))‖^2≤
      (∑a∈s,‖WithLp.toLp 2 (h a)‖)*
        (∑a∈s,‖WithLp.toLp 2 (h a)‖*‖WithLp.toLp 2 (v a)‖^2) := by
  classical
  have he : matrixEuclidean (∑a∈s,vecMulVec (h a) (v a))=
      ∑a∈s,matrixEuclidean (vecMulVec (h a) (v a)) := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
      rw [sum_insert ha,sum_insert ha,←ih]
      rfl

  rw [he]
  exact weighted_norm_square s (fun a=>matrixEuclidean (vecMulVec (h a) (v a)))
    (fun a=>‖WithLp.toLp 2 (h a)‖) (fun a=>‖WithLp.toLp 2 (v a)‖)
    (fun _ _=>norm_nonneg _)
    (fun a _=>(outer_frobenius_norm (h a) (v a)).le)

end GramCov.StableEstimates
