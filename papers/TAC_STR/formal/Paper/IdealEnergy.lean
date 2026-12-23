import Paper.ScoreComparison
import Paper.StableKernel
import Paper.CrossEnergy
set_option autoImplicit false
namespace GramCov.ScoreComparison
open Matrix RLS Real MeasureTheory ProbabilityTheory Filter Set AuxiliaryCovariance
open scoped BigOperators MatrixOrder ProbabilityTheory

theorem actual_stable_noise_prefix_energy {Ω : Type*} {m : ℕ}
    (F : Mat m) (c : Vec m) (hc : ∀i,Summable (fun j=>|((F^j) *ᵥc) i|))
    (w : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    (∑t∈Finset.range N,‖WithLp.toLp 2 (linearNoiseRun F c w t ω)‖^2)≤
      (∑i,(∑'j,|((F^j) *ᵥc) i|)^2)*(∑j∈Finset.range N,(w j ω)^2) := by
  classical
  have hcoord (i : Fin m):
      (∑t : Fin N,(linearNoiseRun F c w t.val ω i)^2)≤
        (∑'j,|((F^j) *ᵥc) i|)^2*(∑j : Fin N,(w j.val ω)^2):=by
    have hh:=finite_filter_energy (fun t j : Fin N=>causalKernel (fun n=>((F^n) *ᵥc) i) j t)
      (fun j : Fin N=>w j.val ω) (∑'j,|((F^j) *ᵥc) i|) (∑'j,|((F^j) *ᵥc) i|)
      (fun t=>causal_kernel_column _ (hc i) N t) (fun j=>causal_kernel_row _ (hc i) N j)
      (tsum_nonneg (fun j=>abs_nonneg _))
    have he (t : Fin N):linearNoiseRun F c w t.val ω i=
        ∑j : Fin N,causalKernel (fun n=>((F^n) *ᵥc) i) j t*w j.val ω:=by
      have hh:=finite_noise_state_is_actual_run F c w N t ω
      exact (congrFun hh i).symm
    simpa only [he,pow_two] using hh
  have hsum:=Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>hcoord i)
  simp only [←Finset.sum_mul] at hsum
  rw [Finset.sum_comm] at hsum
  rw [←Fin.sum_univ_eq_sum_range (fun t : ℕ=>‖WithLp.toLp 2 (linearNoiseRun F c w t ω)‖^2) N,
    ←Fin.sum_univ_eq_sum_range (fun j : ℕ=>(w j ω)^2) N]
  simpa only [←Paper002.coordinate_square_euclidean,Paper002.coordinateSquare] using hsum

theorem actual_ideal_prefix_energy {Ω : Type*} {m d : ℕ}
    (E : Matrix (Fin d) (Fin m) ℝ) (hE : Eᵀ*E=1) (F : Mat m) (c : Vec m)
    (hc : ∀i,Summable (fun j=>|((F^j) *ᵥc) i|)) (w : ℕ → Ω → ℝ) (r : ℕ → Ω → Vec d)
    (Q B L : ℝ) (hQ : 0≤Q) (hB : 0≤B) (hL : 0≤L)
    (hr : ∀t ω,‖WithLp.toLp 2 (r t ω)‖≤Q)
    (ω : Ω) (hw : ∀N : ℕ,(∑j∈Finset.range N,(w j ω)^2)≤B*(L+N)) (N : ℕ) :
    (∑t∈Finset.range N,‖WithLp.toLp 2 (idealRegressor E F c w r t ω)‖^2)≤
      (2*(∑i,(∑'j,|((F^j) *ᵥc) i|)^2)*B+2*Q^2)*(L+N) := by
  have hsum:(∑t∈Finset.range N,‖WithLp.toLp 2 (idealRegressor E F c w r t ω)‖^2)≤
      (∑t∈Finset.range N,(2*‖WithLp.toLp 2 (linearNoiseRun F c w t ω)‖^2+2*Q^2)):=by
    apply Finset.sum_le_sum
    intro t ht
    have hh:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (WithLp.toLp 2 (E *ᵥlinearNoiseRun F c w t ω)) (WithLp.toLp 2 (r t ω))) 2
    have hd:=sq_nonneg (‖WithLp.toLp 2 (E *ᵥlinearNoiseRun F c w t ω)‖-‖WithLp.toLp 2 (r t ω)‖)
    have he:=AuxiliaryDrift.embedding_preserves_square E hE (linearNoiseRun F c w t ω)
    have hr2:=pow_le_pow_left₀ (norm_nonneg _) (hr t ω) 2
    change ‖WithLp.toLp 2 (E *ᵥlinearNoiseRun F c w t ω+r t ω)‖^2≤_
    rw [WithLp.toLp_add]
    nlinarith
  have hn:=actual_stable_noise_prefix_energy F c hc w N ω
  have hk:0≤(∑i,(∑'j,|((F^j) *ᵥc) i|)^2):=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hb:=mul_le_mul_of_nonneg_left (hw N) hk
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  nlinarith [mul_nonneg hL (sq_nonneg Q)]

theorem centered_matrix_prefix_bound {m : ℕ} (z : ℕ → Vec m)
    (L B : ℝ) (hL : 0≤L) (hB : 0≤B)
    (henergy : ∀t : ℕ,(∑j∈Finset.range t,‖WithLp.toLp 2 (z j)‖^2)≤B*(L+t))
    (t : ℕ) (x : Vec m) :
    let Xi:=∑j∈Finset.range t,(vecMulVec (z j) (z j)-(1:Mat m))
    ‖WithLp.toLp 2 (Xi *ᵥx)‖^2≤((m:ℝ)*(B+1))^2*(L+t)^2*‖WithLp.toLp 2 x‖^2 := by
  let Xi:=∑j∈Finset.range t,(vecMulVec (z j) (z j)-(1:Mat m))
  have he (i k : Fin m):|Xi i k|≤(B+1)*(L+t):=by
    have hout (j : ℕ):|(z j i)*(z j k)|≤‖WithLp.toLp 2 (z j)‖^2:=by
      rw [abs_mul]
      have hi:=AuxiliaryDrift.euclidean_coordinate_norm_le (z j) i
      have hk:=AuxiliaryDrift.euclidean_coordinate_norm_le (z j) k
      calc _≤‖WithLp.toLp 2 (z j)‖*‖WithLp.toLp 2 (z j)‖:=mul_le_mul hi hk (abs_nonneg _) (norm_nonneg _)
           _=_:=by ring
    have hone:|(1:Mat m) i k|≤1:=by by_cases hh:i=k <;> simp [Matrix.one_apply,hh]
    have hs:|Xi i k|≤∑j∈Finset.range t,(‖WithLp.toLp 2 (z j)‖^2+1):=by
      dsimp only [Xi]
      simp only [Matrix.sum_apply,Matrix.sub_apply,Matrix.vecMulVec_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _=>
        (abs_sub _ _).trans (add_le_add (hout j) hone)))
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hs
    nlinarith [henergy t]
  have hs:(∑i,∑k,Xi i k^2)≤((m:ℝ)*(B+1))^2*(L+t)^2:=by
    calc _≤∑_i : Fin m,∑_k : Fin m,((B+1)*(L+t))^2:=by
           apply Finset.sum_le_sum
           intro i _
           apply Finset.sum_le_sum
           intro k _
           simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he i k) 2
         _=_:=by simp;ring
  have hh:=matrix_vector_energy_bound Xi x
  have hb:=mul_le_mul_of_nonneg_right hs (show 0≤∑i : Fin m,(x i)^2 from Finset.sum_nonneg (fun i _=>sq_nonneg (x i)))
  simpa only [←Paper002.coordinate_square_euclidean,Paper002.coordinateSquare] using hh.trans hb

end GramCov.ScoreComparison
