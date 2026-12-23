import TAC.SectionIII
import Mathlib.Tactic.Positivity
namespace TAC
open Filter Asymptotics
-- main.tex 266–281. Formulate Lemma 3 by excluding arbitrarily late
-- witnesses for each fixed triple of constants, without assuming a rate for L.
theorem path_rate (R r L H : ℕ → ℝ) (hm : Monotone R) (hR : ∀ n, 0 ≤ R n)
    (hl : ∀ N : ℕ, ∃ n ≥ N, R n ≤ (n:ℝ)/4)
    (hg : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, r n ≤ K*((n:ℝ)+R n))
    (hr : Monotone r)
    (hno : ∀ A B C : ℝ, 0 < A → 0 < B → 0 < C →
      ∀ᶠ n : ℕ in atTop, r (2*n) ≤ A*n → L (2*n) ≤ B*Real.log n → C*H n < Real.log n)
    (hlocal : ¬ R =o[atTop] logSq → ∀ A : ℝ, 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, r (4*n) ≤ A*n →
      L (2*n) ≤ B*Real.log n ∧ R n ≤ (1+H n)*(B*Real.log n)) :
    R =o[atTop] logSq := by
  by_contra hf
  have bad := hf
  rw [isLittleO_iff] at bad
  push_neg at bad
  obtain ⟨c,hc,hbad⟩ := bad
  obtain ⟨K,hK,hg'⟩ := hg
  obtain ⟨B,hB,hb⟩ := hlocal hf (8*K) (by positivity)
  have hall := hno (8*K) B (2*B/c) (by positivity) hB (by positivity)
  have hs : ∀ᶠ n : ℕ in atTop, c*logSq n ≤ (n:ℝ) := by
    filter_upwards [logSq_sublinear.def (inv_pos.mpr hc)] with n hn
    rw [Real.norm_of_nonneg (show 0 ≤ logSq n from sq_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg n)] at hn
    exact (le_inv_mul_iff₀ hc).mp hn
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((((hall.and hb).and hg').and hs).and (ht.eventually (eventually_ge_atTop (2*B/c)))).and
      (eventually_ge_atTop 1))
  have freq : ∃ t ≥ N, c * ‖logSq t‖ < ‖R t‖ := by
    by_contra! h
    exact hbad (eventually_atTop.2 ⟨N,h⟩)
  obtain ⟨t,ht',hbad'⟩ := freq
  rw [Real.norm_of_nonneg (hR t),Real.norm_of_nonneg (show 0 ≤ logSq t from sq_nonneg _)] at hbad'
  obtain ⟨n,hn,hn',hn4⟩ := dilation R hm hl t (hN t ht').2 c hbad'.le
    (fun j hj => (hN j (ht'.trans hj)).1.1.2)
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,_⟩,_⟩,h3⟩,_⟩ := hN n (ht'.trans hn)
  have h4 := (hN (4*n) (by omega)).1.1.1.2
  push_cast at h4
  have hu : r (4*n) ≤ 8*K*n := by nlinarith [mul_le_mul_of_nonneg_left hn4 hK.le]
  obtain ⟨hL,hU⟩ := h2 hu
  have hx := h1 ((hr (by omega)).trans hu) hL
  have hp := lt_of_lt_of_le (by positivity : 0 < 2*B/c) h3
  have hy := (div_le_iff₀ hc).mp h3
  have hz := (div_lt_iff₀ hc).mp (show 2*B*H n/c < Real.log n by
    rw [← div_mul_eq_mul_div]; exact hx)
  unfold logSq at hn'
  nlinarith only [hn',hU,mul_lt_mul_of_pos_right hz hp,mul_le_mul_of_nonneg_right hy hp.le]
end TAC
