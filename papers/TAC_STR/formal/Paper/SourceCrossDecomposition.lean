import Paper.SourceCrossPrefixEnergy
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Matrix Real
open scoped BigOperators
namespace GramCov.RecordMeasure

theorem norm_four_add_square {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a+b+c+d‖^2≤4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2) := by
  have h : ‖a+b+c+d‖≤‖a‖+‖b‖+‖c‖+‖d‖ := by
    exact (norm_add_le _ _).trans (add_le_add_right
      ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)
  have hs:=pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖a‖-‖d‖),
    sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖b‖-‖d‖),sq_nonneg (‖c‖-‖d‖)]

theorem cross_prefix_exact_decomposition {m d : ℕ} (Z : Matrix (Fin m) (Fin d) ℝ)
    (z ξ : ℕ→Fin m→ℝ) (v e : ℕ→Fin d→ℝ) (N : ℕ) :
    Z+(∑t∈Finset.range N,Matrix.vecMulVec (z t+ξ t) (v t+e t))=
    Z+(∑t∈Finset.range N,Matrix.vecMulVec (z t) (v t))+
      (∑t∈Finset.range N,Matrix.vecMulVec (z t) (e t))+
      (∑t∈Finset.range N,Matrix.vecMulVec (ξ t) (v t+e t)) := by
  simp_rw [Matrix.add_vecMulVec,Matrix.vecMulVec_add,Finset.sum_add_distrib]
  abel

theorem cross_prefix_operator_energy {m d : ℕ} (Z : Matrix (Fin m) (Fin d) ℝ)
    (z ξ : ℕ→Fin m→ℝ) (v e : ℕ→Fin d→ℝ) (N : ℕ) :
    ‖GramCov.euclideanOperator (Z+∑t∈Finset.range N,Matrix.vecMulVec (z t+ξ t) (v t+e t))‖^2≤
    4*(‖GramCov.euclideanOperator Z‖^2+
      ‖GramCov.euclideanOperator (∑t∈Finset.range N,Matrix.vecMulVec (z t) (v t))‖^2+
      (∑t∈Finset.range N,‖WithLp.toLp 2 (z t)‖^2)*(∑t∈Finset.range N,‖WithLp.toLp 2 (e t)‖^2)+
      (∑t∈Finset.range N,‖WithLp.toLp 2 (ξ t)‖^2)*(∑t∈Finset.range N,‖WithLp.toLp 2 (v t+e t)‖^2)) := by
  rw [cross_prefix_exact_decomposition]
  simp only [GramCov.euclidean_operator_add]
  have h:=norm_four_add_square (GramCov.euclideanOperator Z)
    (GramCov.euclideanOperator (∑t∈Finset.range N,Matrix.vecMulVec (z t) (v t)))
    (GramCov.euclideanOperator (∑t∈Finset.range N,Matrix.vecMulVec (z t) (e t)))
    (GramCov.euclideanOperator (∑t∈Finset.range N,Matrix.vecMulVec (ξ t) (v t+e t)))
  have he:=outer_prefix_operator_energy z e N
  have hξ:=outer_prefix_operator_energy ξ (fun t=>v t+e t) N
  linarith

theorem preburst_vector_prefix_add_energy {d : ℕ} (v e : ℕ→Fin d→ℝ) (N : ℕ) :
    (∑t∈Finset.range N,‖WithLp.toLp 2 (v t+e t)‖^2)≤
    2*((∑t∈Finset.range N,‖WithLp.toLp 2 (v t)‖^2)+(∑t∈Finset.range N,‖WithLp.toLp 2 (e t)‖^2)) := by
  calc
    _≤∑t∈Finset.range N,2*(‖WithLp.toLp 2 (v t)‖^2+‖WithLp.toLp 2 (e t)‖^2) := by
      apply Finset.sum_le_sum
      intro t ht
      rw [WithLp.toLp_add]
      have h:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (WithLp.toLp 2 (v t)) (WithLp.toLp 2 (e t))) 2
      nlinarith [sq_nonneg (‖WithLp.toLp 2 (v t)‖-‖WithLp.toLp 2 (e t)‖)]
    _=_ := by rw [←Finset.mul_sum,Finset.sum_add_distrib]

end GramCov.RecordMeasure
