import Paper.AnalyticRealBridge
import Paper.PerturbationEnergy
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Matrix Real
open scoped BigOperators
namespace GramCov.RecordMeasure

theorem real_operator_square_le_frobenius {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    ‖GramCov.euclideanOperator A‖^2≤∑i,∑j,A i j^2 := by
  let S:=∑i,∑j,A i j^2
  have hS : 0≤S:=Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have hNorm : ‖GramCov.euclideanOperator A‖≤Real.sqrt S:=by
    apply (GramCov.euclideanOperator A).opNorm_le_bound (Real.sqrt_nonneg _)
    intro v
    have he:=GramCov.matrix_vector_energy_bound A (WithLp.ofLp v)
    have hn : ‖GramCov.euclideanOperator A v‖^2=∑i,(A*ᵥWithLp.ofLp v) i^2:=by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs,sq_abs]
      rfl
    have hv : ‖v‖^2=∑j,WithLp.ofLp v j^2:=by
      simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
      rfl
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt hS,hn,hv]
    exact he
  have hh:=pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  rwa [Real.sq_sqrt hS] at hh

theorem outer_prefix_frobenius_energy {m d : ℕ} (x : ℕ→Fin m→ℝ) (y : ℕ→Fin d→ℝ) (N : ℕ) :
    (∑i,∑j,(∑t∈Finset.range N,Matrix.vecMulVec (x t) (y t)) i j^2)≤
      (∑t∈Finset.range N,‖WithLp.toLp 2 (x t)‖^2)*(∑t∈Finset.range N,‖WithLp.toLp 2 (y t)‖^2) := by
  simp only [Matrix.sum_apply,Matrix.vecMulVec_apply]
  have hb : (∑i : Fin m,∑j : Fin d,(∑t∈Finset.range N,x t i*y t j)^2)≤
      (∑i : Fin m,∑t∈Finset.range N,(x t i)^2)*(∑j : Fin d,∑t∈Finset.range N,(y t j)^2):=by
    calc
      _≤∑i : Fin m,∑j : Fin d,(∑t∈Finset.range N,(x t i)^2)*(∑t∈Finset.range N,(y t j)^2):=by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun t=>x t i) (fun t=>y t j)
      _=_:=by simp_rw [←Finset.mul_sum];rw [←Finset.sum_mul]
  have hx : (∑i : Fin m,∑t∈Finset.range N,(x t i)^2)=∑t∈Finset.range N,‖WithLp.toLp 2 (x t)‖^2:=by
    rw [Finset.sum_comm]
    simp only [EuclideanSpace.norm_sq_eq,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
  have hy : (∑j : Fin d,∑t∈Finset.range N,(y t j)^2)=∑t∈Finset.range N,‖WithLp.toLp 2 (y t)‖^2:=by
    rw [Finset.sum_comm]
    simp only [EuclideanSpace.norm_sq_eq,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
  rwa [hx,hy] at hb

theorem outer_prefix_operator_energy {m d : ℕ} (x : ℕ→Fin m→ℝ) (y : ℕ→Fin d→ℝ) (N : ℕ) :
    ‖GramCov.euclideanOperator (∑t∈Finset.range N,Matrix.vecMulVec (x t) (y t))‖^2≤
      (∑t∈Finset.range N,‖WithLp.toLp 2 (x t)‖^2)*(∑t∈Finset.range N,‖WithLp.toLp 2 (y t)‖^2) :=
  (real_operator_square_le_frobenius _).trans (outer_prefix_frobenius_energy x y N)

end GramCov.RecordMeasure
