import Paper.BurstWeakLags
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Matrix Polynomial PowerSeries MeasureTheory Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow

theorem weak_end_state_square_mono (q : ℤ → ℝ) (d k : ℕ) (hdk : d≤k) :
    ‖WithLp.toLp 2 (weakEndState q 0 d)‖^2≤‖WithLp.toLp 2 (weakEndState q 0 k)‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,PiLp.toLp_apply,weakEndState,zero_sub,Real.norm_eq_abs,sq_abs]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>(q (-(i:ℤ)-1))^2) d,
    Fin.sum_univ_eq_sum_range (fun i : ℕ=>(q (-(i:ℤ)-1))^2) k]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hdk) (fun _ _ _=>sq_nonneg _)

-- latex/main.tex:1041-1048. All k+1 original weak lags retain the same initial q history.
theorem initially_known_weak_lag_energy (D : ℝ[X]) (c : ℕ → ℝ)
    (hc : Summable (fun n=>|c n|)) (k : ℕ) (hdk : D.natDegree≤k) :
    ∃C : ℝ,0≤C ∧ ∀(q r : ℤ → ℝ) (T : ℕ),
      (∑t∈Finset.range T,‖WithLp.toLp 2 (fun i : Fin (k+1)=>
        initialKnownWeakSignal D c q r ((t:ℤ)-(i:ℤ)))‖^2)≤
      C*(‖WithLp.toLp 2 (weakEndState q 0 k)‖^2+∑t∈Finset.range T,(r (t:ℤ))^2) := by
  obtain ⟨C,hC,hknown⟩:=initially_known_weak_prefix_energy D c hc
  refine ⟨(k+1:ℕ)*(C+1),by positivity,?_⟩
  intro q r T
  have hh:=weak_lag_prefix_energy k T (initialKnownWeakSignal D c q r)
  have he : weakEndState (initialKnownWeakSignal D c q r) 0 k=weakEndState q 0 k:=by
    funext i
    simp only [weakEndState,zero_sub]
    exact initial_known_weak_negative_history D c q r _ (by omega)
  rw [he] at hh
  have hp:=hknown q r T
  have hmono:=weak_end_state_square_mono q D.natDegree k hdk
  have hm:=mul_le_mul_of_nonneg_left hmono hC
  have hkk : (0:ℝ)≤(k+1:ℕ):=Nat.cast_nonneg _
  have hstep:=mul_le_mul_of_nonneg_left (show
      (∑t∈Finset.range T,(initialKnownWeakSignal D c q r (t:ℤ))^2)+‖WithLp.toLp 2 (weakEndState q 0 k)‖^2≤
      (C+1)*(‖WithLp.toLp 2 (weakEndState q 0 k)‖^2+∑t∈Finset.range T,(r (t:ℤ))^2) by
      nlinarith only [hp,hm,Finset.sum_nonneg (s:=Finset.range T) (f:=fun t : ℕ=>(r (t:ℤ))^2) (fun _ _=>sq_nonneg _)]) hkk
  exact hh.trans (by nlinarith only [hstep])

theorem residual_weak_lag_energy (c : ℕ → ℝ) (hc : Summable (fun n=>|c n|))
    (ε : ℤ → ℝ) (k T : ℕ) :
    (∑t∈Finset.range T,‖WithLp.toLp 2 (fun i : Fin (k+1)=>residualWeakSignal c ε ((t:ℤ)-(i:ℤ)))‖^2)≤
      (k+1:ℕ)*(∑'n,|c n|)^2*(∑t∈Finset.range T,(ε (t:ℤ))^2) := by
  have hh:=weak_lag_prefix_energy k T (residualWeakSignal c ε)
  have he : weakEndState (residualWeakSignal c ε) 0 k=0:=by
    funext i
    simp only [weakEndState,zero_sub,Pi.zero_apply]
    exact residual_weak_negative_history c ε _ (by omega)
  rw [he,WithLp.toLp_zero,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero] at hh
  have hp:=residual_weak_prefix_energy c hc ε T
  exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) (k+1))])

end GramCov.RecordMeasure
