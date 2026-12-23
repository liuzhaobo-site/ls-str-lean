import TAC.Scale10
namespace TAC
open Real
set_option maxHeartbeats 1200000
-- main.tex 196–206, 305–310, 386–397. One entry radius works for every restart.
theorem stratum11 (H K C δ σ : ℝ) (hH : 4 ≤ H) (hK : 1 ≤ K) (hC : 0<C) (hd : 0<δ) :
    ∃ a : ℝ, 0<a ∧ ∀ (j : ℕ) (L V x M : ℝ), 0<L → ↑j ≤ L → L < ↑j+1 →
    0≤V → 0≤x → 0≤M → 1+V+x+log (1+M/L) ≤ a*L →
    H ≤ (j:ℝ) ∧ V ≤ δ^4*j/16 ∧ K*(1+x) ≤ j ∧ C*(1+x) ≤ δ^2*j ∧
    σ^2 ≤ δ^2*j ∧ M ≤ exp j := by
  let D := H + K + 16/δ^4 + C/δ^2 + σ^2/δ^2
  have h0 : 0 < 16/δ^4 := by positivity
  have h1 : 0 < C/δ^2 := by positivity
  have h2 : 0 ≤ σ^2/δ^2 := by positivity
  have hD : 4 ≤ D := by unfold D; linarith
  have hp : 0 < D+1 := by linarith
  refine ⟨1/(D+1),by positivity,?_⟩
  intro j L V x M hL _ hu hv hx hm he
  let b := 1+V+x+log (1+M/L)
  have hlog := log_nonneg (show 1 ≤ 1+M/L from le_add_of_nonneg_right (div_nonneg hm hL.le))
  have hb : 1 ≤ b := by unfold b; linarith
  have hb0 : 0 ≤ b := by linarith
  have hs : D*b ≤ j := by
    rw [one_div,inv_mul_eq_div] at he
    have h : b * (D+1) ≤ L := (le_div_iff₀ hp).mp he
    linarith only [hb,h,hu]
  have hk (A y : ℝ) (ha : 0 ≤ A) (ha' : A ≤ D) (hy : y ≤ b) : A*y ≤ j :=
    (mul_le_mul_of_nonneg_left hy ha).trans ((mul_le_mul_of_nonneg_right ha' hb0).trans hs)
  have hj : H ≤ (j:ℝ) := by simpa using hk H 1 (by linarith) (by unfold D; linarith) hb
  refine ⟨hj,?_,hk K _ (by linarith) (by unfold D; linarith) (by unfold b; linarith),?_,?_,?_⟩
  · have h := hk (16/δ^4) V h0.le (by unfold D; linarith) (by unfold b; linarith)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
    linarith only [h]
  · have h := hk (C/δ^2) (1+x) h1.le (by unfold D; linarith) (by unfold b; linarith)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
    linarith only [h]
  · have h := hk (σ^2/δ^2) 1 h2 (by unfold D; linarith) hb
    rw [mul_one,div_le_iff₀ (by positivity)] at h
    linarith only [h]
  have hh := hk 4 (log (1+M/L)) (by norm_num) hD (by unfold b; linarith)
  have hM : 1+M/L ≤ exp (j/4) :=
    (log_le_iff_le_exp (by positivity)).mp (by linarith)
  have hL' : L ≤ exp (3*j/4) := by
    rw [show 3*(j:ℝ)/4 = 3*j/8+3*j/8 by ring,exp_add,← sq]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) 2)
    nlinarith [show 4 ≤ (j:ℝ) by linarith]
  have hf := (div_le_iff₀ hL).mp (show M/L ≤ exp (j/4) by linarith)
  refine hf.trans ((mul_le_mul_of_nonneg_left hL' (exp_pos _).le).trans_eq ?_)
  rw [← exp_add]; congr 1; ring
end TAC
