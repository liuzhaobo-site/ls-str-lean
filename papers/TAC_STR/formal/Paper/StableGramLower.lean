import Paper.StableFrobenius
import Paper.SourceCrossPrefixEnergy
import Paper.CovarianceLower
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

theorem real_operator_le_frobenius {b d : ℕ} (A : Matrix (Fin b) (Fin d) ℝ) :
    ‖GramCov.euclideanOperator A‖≤‖matrixEuclidean A‖ := by
  have hh:=GramCov.RecordMeasure.real_operator_square_le_frobenius A
  rw [←matrix_euclidean_square] at hh
  nlinarith [norm_nonneg (GramCov.euclideanOperator A),norm_nonneg (matrixEuclidean A)]

theorem frobenius_quadratic_bound {b : ℕ} (A : GramCov.RLS.Mat b) (x : GramCov.RLS.Vec b) :
    x⬝ᵥ(A*ᵥx)≤‖matrixEuclidean A‖*‖WithLp.toLp 2 x‖^2 := by
  have hh:=GramCov.euclidean_inner_operator_bound A _ (real_operator_le_frobenius A) (WithLp.toLp 2 x)
  simpa only [GramCov.euclidean_operator_apply,EuclideanSpace.inner_toLp_toLp,star_trivial,dotProduct_comm] using hh

theorem positive_covariance_uniform_lower {b : ℕ} (Q : GramCov.RLS.Mat b) (hQ : Q.PosDef) :
    ∃κ : ℝ,0<κ ∧ ∀x : GramCov.RLS.Vec b,κ*‖WithLp.toLp 2 x‖^2≤x⬝ᵥ(Q*ᵥx) := by
  by_cases hb : 0<b
  · exact GramCov.AuxiliaryCovariance.positive_gram_uniform_lower hb Q hQ
  · have hb0 : b=0:=by omega
    subst b
    refine ⟨1,zero_lt_one,?_⟩
    intro x
    simp [dotProduct,EuclideanSpace.norm_sq_eq]

-- main.tex439–441: true Gram lower bound follows from the centered Gram, keeping the same covariance.
theorem actual_gram_lower_from_centered_norm {b : ℕ} (Q : GramCov.RLS.Mat b)
    (z : ℕ→GramCov.RLS.Vec b) (κ R : ℝ) (hκ : 0<κ)
    (hQ : ∀x : GramCov.RLS.Vec b,κ*‖WithLp.toLp 2 x‖^2≤x⬝ᵥ(Q*ᵥx))
    (n : ℕ) (hn : ‖matrixEuclidean (∑j∈range n,(vecMulVec (z j) (z j)-Q))‖≤(κ/2)*(R+n)) :
    ∀x : GramCov.RLS.Vec b,(κ/2)*(n-R)*‖WithLp.toLp 2 x‖^2≤
      x⬝ᵥ((∑j∈range n,vecMulVec (z j) (z j))*ᵥx) := by
  classical
  intro x
  let X:=∑j∈range n,(vecMulVec (z j) (z j)-Q)
  let G:=∑j∈range n,vecMulVec (z j) (z j)
  have hid : G=(n : ℝ)•Q+X := by
    ext i j
    simp only [G,X,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    rw [Matrix.sum_apply,Matrix.sum_apply]
    simp only [Matrix.sub_apply]
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    ring
  have hb:=frobenius_quadratic_bound (-X) x
  have hnorm : ‖matrixEuclidean (-X)‖=‖matrixEuclidean X‖ := by
    change ‖-matrixEuclidean X‖=‖matrixEuclidean X‖
    exact norm_neg _
  rw [hnorm] at hb
  have hscalar : x⬝ᵥ((-X)*ᵥx)=-(x⬝ᵥ(X*ᵥx)) := by simp only [Matrix.neg_mulVec,dotProduct_neg]
  rw [hscalar] at hb
  have hsmall:=mul_le_mul_of_nonneg_right hn (sq_nonneg ‖WithLp.toLp 2 x‖)
  have hlo:=mul_le_mul_of_nonneg_left (hQ x) (Nat.cast_nonneg n : (0:ℝ)≤n)
  have he : x⬝ᵥ(G*ᵥx)=(n:ℝ)*(x⬝ᵥ(Q*ᵥx))+x⬝ᵥ(X*ᵥx) := by
    rw [hid,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul]
    rfl
  change _≤x⬝ᵥ(G*ᵥx)
  rw [he]
  dsimp only [X] at hb
  nlinarith

end GramCov.StableEstimates
