import Paper.AnalyticRegression
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
namespace GramCov
open Matrix
open scoped BigOperators

noncomputable def euclideanOperator {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

theorem euclidean_operator_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    euclideanOperator A (WithLp.toLp 2 x) = WithLp.toLp 2 (A *ᵥ x) := rfl

theorem euclidean_operator_mul {l m n : Type*} [Fintype l] [DecidableEq l] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    euclideanOperator (A*B) = (euclideanOperator A).comp (euclideanOperator B) := by
  ext x i
  change ((A*B) *ᵥ WithLp.ofLp x) i = (A *ᵥ (B *ᵥ WithLp.ofLp x)) i
  rw [Matrix.mulVec_mulVec]

theorem euclidean_operator_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A B : Matrix m n ℝ) : euclideanOperator (A+B) = euclideanOperator A + euclideanOperator B := by
  ext x i
  exact congrFun (Matrix.add_mulVec A B (WithLp.ofLp x)) i

theorem euclidean_operator_sub {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A B : Matrix m n ℝ) : euclideanOperator (A-B) = euclideanOperator A - euclideanOperator B := by
  ext x i
  exact congrFun (Matrix.sub_mulVec A B (WithLp.ofLp x)) i

theorem euclidean_operator_one {n : Type*} [Fintype n] [DecidableEq n] :
    euclideanOperator (1 : Matrix n n ℝ) = ContinuousLinearMap.id ℝ _ := by
  ext x i
  exact congrFun (Matrix.one_mulVec (WithLp.ofLp x)) i

theorem euclidean_operator_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (a : ℝ) (A : Matrix m n ℝ) : euclideanOperator (a • A) = a • euclideanOperator A := by
  ext x i
  exact congrFun (Matrix.smul_mulVec a A (WithLp.ofLp x)) i

theorem euclidean_inverse_norm_bound {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : IsUnit A.det) (a : ℝ) (ha : 0 < a)
    (hlower : ∀ x : EuclideanSpace ℝ n,
      a * ‖x‖^2 ≤ inner ℝ x (euclideanOperator A x)) :
    ‖euclideanOperator A⁻¹‖ ≤ 1/a := by
  apply (euclideanOperator A⁻¹).opNorm_le_bound (by positivity)
  intro x
  let u := euclideanOperator A⁻¹ x
  have he : euclideanOperator A u = x := by
    change ((euclideanOperator A).comp (euclideanOperator A⁻¹)) x = x
    rw [← euclidean_operator_mul, Matrix.mul_nonsing_inv A hA, euclidean_operator_one]
    rfl
  have hl := hlower u
  rw [he] at hl
  have hc := real_inner_le_norm u x
  have hh : a*‖u‖^2 ≤ ‖u‖*‖x‖ := hl.trans hc
  change ‖u‖ ≤ (1/a)*‖x‖
  by_cases hu : ‖u‖ = 0
  · rw [hu]; positivity
  · have hu0 : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
    have hh0 : ‖u‖*(a*‖u‖) ≤ ‖u‖*‖x‖ := by nlinarith [hh]
    have hmul := (mul_le_mul_iff_right₀ hu0).mp hh0
    have hd : ‖u‖ ≤ ‖x‖/a := (le_div_iff₀ ha).mpr (by nlinarith [hmul])
    simpa only [div_eq_mul_inv, mul_comm, one_mul, mul_one] using hd

theorem euclidean_inner_action {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : n → ℝ) :
    inner ℝ (WithLp.toLp 2 x) (euclideanOperator A (WithLp.toLp 2 x)) = x ⬝ᵥ (A *ᵥ x) := by
  rw [euclidean_operator_apply, EuclideanSpace.inner_toLp_toLp]
  simp only [star_trivial, dotProduct_comm]

theorem euclidean_coercive_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (a : ℝ) (ha : 0 < a)
    (hlower : ∀ x : EuclideanSpace ℝ n,
      a * ‖x‖^2 ≤ inner ℝ x (euclideanOperator A x)) : IsUnit A.det := by
  apply (Matrix.isUnit_iff_isUnit_det A).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  have hz : A *ᵥ (x-y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hh := hlower (WithLp.toLp 2 (x-y))
  rw [euclidean_operator_apply, hz, WithLp.toLp_zero, inner_zero_right] at hh
  have hnorm : ‖WithLp.toLp 2 (x-y)‖ = 0 := by
    have hh0 : ‖WithLp.toLp 2 (x-y)‖^2 ≤ 0 := (mul_le_mul_iff_right₀ ha).mp (by simpa only [mul_zero] using hh)
    nlinarith [sq_nonneg ‖WithLp.toLp 2 (x-y)‖, norm_nonneg (WithLp.toLp 2 (x-y))]
  apply sub_eq_zero.mp
  have he := congrArg WithLp.ofLp (norm_eq_zero.mp hnorm)
  exact he

theorem euclidean_inner_operator_bound {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (K : ℝ) (hA : ‖euclideanOperator A‖ ≤ K)
    (x : EuclideanSpace ℝ n) : inner ℝ x (euclideanOperator A x) ≤ K*‖x‖^2 := by
  calc
    _ ≤ ‖x‖*‖euclideanOperator A x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖*(‖euclideanOperator A‖*‖x‖) := by
      exact mul_le_mul_of_nonneg_left ((euclideanOperator A).le_opNorm x) (norm_nonneg _)
    _ ≤ ‖x‖*(K*‖x‖) := by gcongr
    _ = _ := by ring

theorem weak_moment_coercive {n : Type*} [Fintype n] [DecidableEq n]
    (W W₀ E : Matrix n n ℝ) (a L H : ℝ)
    (hW : W = W₀ + a • (1:Matrix n n ℝ) + E)
    (hE : ‖euclideanOperator E‖ ≤ H)
    (hlower : ∀ x : EuclideanSpace ℝ n,
      (L+a)*‖x‖^2 ≤ inner ℝ x (euclideanOperator W x)) :
    ∀ x : EuclideanSpace ℝ n, (L-H)*‖x‖^2 ≤ inner ℝ x (euclideanOperator W₀ x) := by
  intro x
  have hb := hlower x
  rw [hW, euclidean_operator_add, euclidean_operator_add, euclidean_operator_smul,
    euclidean_operator_one] at hb
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hb
  have he := euclidean_inner_operator_bound E H hE x
  nlinarith

end GramCov
