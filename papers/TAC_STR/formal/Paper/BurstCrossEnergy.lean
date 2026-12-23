import Paper.AnalyticRealBridge
import LegacyPaper002.RLS
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Polynomial Paper002
open scoped BigOperators
namespace GramCov.RecordMeasure

noncomputable def crossPrefix {m k : ℕ} (z : ℕ → Vec m) (ψ : ℕ → Vec k) (T : ℕ) : Matrix (Fin m) (Fin k) ℝ:=
  ∑t∈Finset.range T,Matrix.vecMulVec (z t) (ψ t)

-- A harmless fixed dimension factor suffices; this is the true Euclidean operator norm.
theorem rectangular_operator_frobenius_square {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    ‖GramCov.euclideanOperator A‖^2≤((m*k:ℕ):ℝ)*(∑i,∑j,(A i j)^2) := by
  let E:=∑i,∑j,(A i j)^2
  have hE : 0≤E:=by dsimp [E];positivity
  have hentry (i : Fin m) (j : Fin k) : |A i j|≤Real.sqrt E:=by
    have h₁ : (A i j)^2≤∑j',(A i j')^2:=Finset.single_le_sum (f:=fun j'=>(A i j')^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ j)
    have h₂ : (∑j',(A i j')^2)≤E:=Finset.single_le_sum (f:=fun i'=>∑j',(A i' j')^2)
      (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (Finset.mem_univ i)
    exact (Real.le_sqrt (abs_nonneg _) hE).mpr (by simpa only [sq_abs] using h₁.trans h₂)
  have hh:=GramCov.real_operator_norm_of_entries A (Real.sqrt E) (Real.sqrt_nonneg _) hentry
  have hs:=pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hdim : 0≤(m:ℝ)*(k:ℝ):=by positivity
  simpa only [mul_pow,Real.sq_sqrt hdim,Real.sq_sqrt hE,Nat.cast_mul] using hs

theorem cross_prefix_frobenius_energy {m k : ℕ} (z : ℕ → Vec m) (ψ : ℕ → Vec k) (T : ℕ) :
    (∑i,∑j,(crossPrefix z ψ T i j)^2)≤
      (∑t∈Finset.range T,‖WithLp.toLp 2 (z t)‖^2)*(∑t∈Finset.range T,‖WithLp.toLp 2 (ψ t)‖^2) := by
  simp only [crossPrefix,Matrix.sum_apply,Matrix.vecMulVec_apply]
  calc
    _≤∑i,∑j,(∑t∈Finset.range T,(z t i)^2)*(∑t∈Finset.range T,(ψ t j)^2):=by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) (fun t=>z t i) (fun t=>ψ t j)
    _=(∑i,∑t∈Finset.range T,(z t i)^2)*(∑j,∑t∈Finset.range T,(ψ t j)^2):=by rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i hi;rw [Finset.mul_sum]
    _=_:=by
      rw [Finset.sum_comm (s:=Finset.univ),Finset.sum_comm (s:=Finset.univ)]
      simp only [EuclideanSpace.norm_sq_eq,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]

theorem vector_prefix_add_energy {m : ℕ} (f g : ℕ → Vec m) (T : ℕ) :
    (∑t∈Finset.range T,‖WithLp.toLp 2 (f t+g t)‖^2)≤
      2*((∑t∈Finset.range T,‖WithLp.toLp 2 (f t)‖^2)+(∑t∈Finset.range T,‖WithLp.toLp 2 (g t)‖^2)) := by
  calc
    _≤∑t∈Finset.range T,2*(‖WithLp.toLp 2 (f t)‖^2+‖WithLp.toLp 2 (g t)‖^2):=by
      apply Finset.sum_le_sum
      intro t ht
      rw [WithLp.toLp_add]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le)
    _=_:=by rw [←Finset.mul_sum,Finset.sum_add_distrib]

theorem four_operator_square_le {m k : ℕ} (A B C D : Matrix (Fin m) (Fin k) ℝ) :
    ‖GramCov.euclideanOperator (A+B+C+D)‖^2≤
      4*(‖GramCov.euclideanOperator A‖^2+‖GramCov.euclideanOperator B‖^2+
        ‖GramCov.euclideanOperator C‖^2+‖GramCov.euclideanOperator D‖^2) := by
  simp_rw [GramCov.euclidean_operator_add]
  have h₁ : ‖GramCov.euclideanOperator A+GramCov.euclideanOperator B‖≤‖GramCov.euclideanOperator A‖+‖GramCov.euclideanOperator B‖:=norm_add_le _ _
  have h₂ : ‖GramCov.euclideanOperator C+GramCov.euclideanOperator D‖≤‖GramCov.euclideanOperator C‖+‖GramCov.euclideanOperator D‖:=norm_add_le _ _
  have hsum : ‖GramCov.euclideanOperator A+GramCov.euclideanOperator B+GramCov.euclideanOperator C+GramCov.euclideanOperator D‖≤
      (‖GramCov.euclideanOperator A‖+‖GramCov.euclideanOperator B‖)+(‖GramCov.euclideanOperator C‖+‖GramCov.euclideanOperator D‖):=by
    rw [add_assoc (GramCov.euclideanOperator A+GramCov.euclideanOperator B)]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  have hsq:=(pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans (add_sq_le)
  have ha : (‖GramCov.euclideanOperator A‖+‖GramCov.euclideanOperator B‖)^2≤2*(‖GramCov.euclideanOperator A‖^2+‖GramCov.euclideanOperator B‖^2):=add_sq_le
  have hb : (‖GramCov.euclideanOperator C‖+‖GramCov.euclideanOperator D‖)^2≤2*(‖GramCov.euclideanOperator C‖^2+‖GramCov.euclideanOperator D‖^2):=add_sq_le
  nlinarith only [hsq,ha,hb]

end GramCov.RecordMeasure
