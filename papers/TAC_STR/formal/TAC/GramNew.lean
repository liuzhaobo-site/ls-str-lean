import TAC.HistoryDirection
import TAC.Arx
open Finset GramCov
namespace TAC.Arx
set_option maxHeartbeats 1200000

-- main.tex 545–553. The tail is nonempty for T>0. No division by T at T=0.
theorem products_summed (q d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T : ℕ) (a : ℕ → EuclideanSpace ℝ (Fin q))
      (b : EuclideanSpace ℝ (Fin q)) (v : EuclideanSpace ℝ (Fin d))
      (e : ℕ → EuclideanSpace ℝ (Fin d)) (m B U : ℝ),
      0 < m → 0 ≤ B → 0 ≤ U →
      (∀ j < T, m ≤ ‖a j‖^2 ∧ ‖a j‖^2 ≤ B) →
      (∀ j ∈ Ico (T/2) T, (T:ℝ)*‖e j‖^2 ≤ U) →
      let D := ∑ j ∈ range T, ‖productCoefficients (a j) v - productCoefficients b (e j)‖^2
      m * T * ‖v‖^2 ≤ K*(D + ‖b‖^2 * U) ∧
      ‖b‖^2 * (∑ j ∈ range T, ‖e j‖^2) ≤ K*(D + B*T*‖v‖^2) := by
  obtain ⟨c,C,hc,hC,h⟩ := product_separation q d
  refine ⟨4*(1+C)/c,by positivity,?_⟩
  intro T a b v e m B U hm hB hU ha he D
  let f := fun j => ‖productCoefficients (a j) v - productCoefficients b (e j)‖^2
  let S := Ico (T/2) T
  have hS : S ⊆ range T := fun j hj => mem_range.mpr (mem_Ico.mp hj).2
  have hD : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have htail : (∑ j ∈ S, ‖e j‖^2) ≤ U := by
    by_cases ht : T = 0
    · simpa [S,ht] using hU
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (T:ℝ))
    rw [mul_sum]
    refine (sum_le_sum he).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.card ≤ T by
      simpa using card_le_card hS)) hU
  constructor
  · have hh : ∑ _j ∈ S, c*m*‖v‖^2 ≤ ∑ j ∈ S, (2*f j + 2*C*‖b‖^2*‖e j‖^2) := by
      refine sum_le_sum fun j hj => le_trans ?_ (h (a j) b v (e j)).1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha j (mem_Ico.mp hj).2).1 hc.le) (sq_nonneg _)
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at hh
    have hu : (∑ j ∈ S, f j) ≤ D := sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
    have hl : (T:ℝ) ≤ 2*S.card := by exact_mod_cast (show T ≤ 2*S.card by simp [S]; omega)
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [hh,hu,mul_le_mul_of_nonneg_right hl (show 0 ≤ c*m*‖v‖^2 by positivity),
      mul_le_mul_of_nonneg_left htail (show 0 ≤ 2*C*‖b‖^2 by positivity),
      mul_nonneg hC.le hD, mul_nonneg (sq_nonneg ‖b‖) hU]
  · have hh : ∑ j ∈ range T, c*‖b‖^2*‖e j‖^2 ≤ ∑ j ∈ range T, (2*f j + 2*C*B*‖v‖^2) := by
      refine sum_le_sum fun j hj => le_trans (h (a j) b v (e j)).2 (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha j (mem_range.mp hj)).2 (by positivity)) (sq_nonneg _)
    rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at hh
    change _ ≤ 2*D + _ at hh
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    have hp : 0 ≤ B*T*‖v‖^2 := by positivity
    linarith only [hh,hD,hp,mul_nonneg hC.le hD,mul_nonneg hC.le hp]

-- main.tex 537–558. Close both products and the full information comparison.
-- x = squared norm of direction, b = squared norm of its B component,
-- n = squared norm of its noise polynomial. S is accumulated noise excitation.
theorem compare_summed (K m B C J : ℝ) (hk : 0 < K) (hm : 0 < m) (hb : 0 ≤ B)
    (hc : 0 < C) (hj : 0 < J) :
    ∃ H : ℝ, 0 < H ∧ ∀ (M M₀ L T R D x n b S δ : ℝ),
      0 ≤ L → 0 ≤ T → 0 ≤ R → 0 ≤ D → 0 ≤ x → 0 ≤ n → 0 ≤ b →
      0 ≤ δ → δ ≤ 1 → H*δ ≤ 1/2 →
      0 ≤ M₀ → (L-T)*x ≤ M₀ → M₀ ≤ M → b ≤ x → n ≤ J*x →
      x ≤ J*(n+b) →
      L*b ≤ C*(M + b*S) →
      R+D ≤ C*(M+δ*L*x) →
      m*T*n ≤ K*(D+b*(C*δ^2*L)) →
      b*S ≤ K*(D+B*T*n) →
      M₀+R+T*n+L*x ≤ (1+6*H)*M := by
  let F := K*(2*C)/m
  let G := K*(C+B*F)
  let H := C+F+J*(J+F+C*(1+G))
  have hf : 0 < F := by unfold F; positivity
  have hg : 0 < G := by unfold G; positivity
  have hh : 0 < H := by unfold H; positivity
  refine ⟨H,hh,?_⟩
  intro M M₀ L T R D x n b S δ hl ht hr hd hx hn hbb hδ hδ1 hs h00 h0 hp hbx hnx hdir hlow hdiag h1 h2
  let Y := M+δ*L*x
  have hm0 := h00.trans hp
  have hy : M ≤ Y := le_add_of_nonneg_right (by positivity)
  have hy0 := hm0.trans hy
  have hd' : D ≤ C*Y := by unfold Y; linarith
  have ht' : T*n ≤ F*Y := by
    unfold F
    rw [div_mul_eq_mul_div,le_div_iff₀ hm]
    have hu : b*(C*δ^2*L) ≤ C*Y := calc
      _ ≤ x*(C*δ^2*L) := mul_le_mul_of_nonneg_right hbx (by positivity)
      _ ≤ C*(δ*L*x) := by
        linarith only [mul_le_mul_of_nonneg_right hδ1 (show 0 ≤ x*C*δ*L by positivity)]
      _ ≤ C*Y := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm0) hc.le
    linarith only [h1,mul_le_mul_of_nonneg_left (add_le_add hd' hu) hk.le]
  have hb' : b*S ≤ G*Y := by
    unfold G
    linarith only [h2,mul_le_mul_of_nonneg_left
      (add_le_add hd' (mul_le_mul_of_nonneg_left ht' hb)) hk.le]
  have hL : L*x ≤ J*(J+F+C*(1+G))*Y := by
    have ha : L*n ≤ (J+F)*Y := by
      by_cases hlt : T ≤ L
      · linarith only [mul_le_mul_of_nonneg_left hnx (sub_nonneg.mpr hlt), ht',mul_le_mul_of_nonneg_left ((h0.trans hp).trans hy) hj.le]
      linarith only [ht',mul_le_mul_of_nonneg_right (not_le.mp hlt).le hn, mul_nonneg hj.le hy0]
    have hb'' : L*b ≤ C*(1+G)*Y := by
      linarith only [hlow,mul_le_mul_of_nonneg_left (add_le_add hy hb') hc.le]
    linarith only [mul_le_mul_of_nonneg_left hdir hl,mul_le_mul_of_nonneg_left (add_le_add ha hb'') hj.le,
      show 0 ≤ J*F*Y by positivity]
  apply gram_closure _ _ _ _ _ _ _ hp (mul_nonneg hl hx) _ _ _ hs
  all_goals rw [← mul_assoc δ L x]
  · have hu : R ≤ C*Y := by unfold Y; linarith
    exact hu.trans (mul_le_mul_of_nonneg_right (show C ≤ H by unfold H; linarith [show 0 ≤ J*(J+F+C*(1+G)) by positivity]) hy0)
  · exact ht'.trans (mul_le_mul_of_nonneg_right (show F ≤ H by unfold H; linarith [show 0 ≤ J*(J+F+C*(1+G)) by positivity]) hy0)
  · exact hL.trans (mul_le_mul_of_nonneg_right (show J*(J+F+C*(1+G)) ≤ H by unfold H; linarith) hy0)

-- main.tex 537–558. L denotes ℓ_T; L₀ is the prior lower bound.
theorem gram_from_diagonal (q d : ℕ) (m B C J : ℝ) (hm : 0 < m) (hb : 0 ≤ B)
    (hc : 0 < C) (hj : 0 < J) :
    ∃ H : ℝ, 0 < H ∧ ∀ (T : ℕ) (a : ℕ → EuclideanSpace ℝ (Fin q))
      (b : EuclideanSpace ℝ (Fin q)) (v : EuclideanSpace ℝ (Fin d))
      (e : ℕ → EuclideanSpace ℝ (Fin d)) (M M₀ L₀ L R x δ : ℝ),
      0 ≤ L → 0 ≤ R → 0 ≤ δ → δ ≤ 1 → H*δ ≤ 1/2 →
      0 ≤ M₀ → L₀*x ≤ M₀ → M₀ ≤ M → L ≤ L₀+T →
      ‖b‖^2 ≤ x → ‖v‖^2 ≤ J*x → x ≤ J*(‖v‖^2+‖b‖^2) →
      (∀ j < T, m ≤ ‖a j‖^2 ∧ ‖a j‖^2 ≤ B) →
      (∀ j ∈ Ico (T/2) T, (T:ℝ)*‖e j‖^2 ≤ C*δ^2*L) →
      L ≤ C*(L₀ + ∑ j ∈ range T, ‖e j‖^2) →
      R + (∑ j ∈ range T, ‖productCoefficients (a j) v - productCoefficients b (e j)‖^2)
        ≤ C*(M+δ*L*x) →
      M₀+R+T*‖v‖^2+L*x ≤ (1+6*H)*M := by
  obtain ⟨K,hk,hp⟩ := products_summed q d
  obtain ⟨H,hh,hu⟩ := compare_summed K m B C J hk hm hb hc hj
  refine ⟨H,hh,?_⟩
  intro T a b v e M M₀ L₀ L R x δ hl hr hd hd1 hs h0 hprior hM hL hbx hnx hdir ha he hlow hdiag
  have hx := (sq_nonneg _).trans hbx
  have hz := hp T a b v e m B (C*δ^2*L) hm hb (by positivity) ha he
  refine hu M M₀ L T R _ x _ _ _ δ hl (by positivity) hr
    (sum_nonneg fun _ _ => sq_nonneg _) hx (sq_nonneg _) (sq_nonneg _) hd hd1 hs h0
    ((mul_le_mul_of_nonneg_right (by linarith : L-T ≤ L₀) hx).trans hprior)
    hM hbx hnx hdir ?_ hdiag hz.1 hz.2
  by_cases ht : 0 ≤ L₀
  · have h := (mul_le_mul_of_nonneg_left hbx ht).trans (hprior.trans hM)
    linarith only [mul_le_mul_of_nonneg_right hlow (sq_nonneg ‖b‖),mul_le_mul_of_nonneg_left h hc.le]
  · have h := (mul_nonpos_of_nonpos_of_nonneg (not_le.mp ht).le (sq_nonneg ‖b‖)).trans (h0.trans hM)
    linarith only [mul_le_mul_of_nonneg_right hlow (sq_nonneg ‖b‖),mul_le_mul_of_nonneg_left h hc.le]

open Polynomial GramCov.SourceWeak Paper002 Paper002.Moment.BurstWindow Matrix
-- main.tex 503–519. Exact frozen direction, including the first complete window.
theorem actual_window (p q : ℕ) (θ a v : Vec (p+(q+1))) (s : Paper002.ClosedState p q)
    (r w : ℕ → ℝ) (n : ℕ) (hn : p+q ≤ n) (U : ℝ) :
    let A := 1-impulseOutputPolynomial p q θ
    let B := impulseInputPolynomial p q θ
    let D := fun x => -impulseOutputPolynomial p q x
    let J := impulseInputPolynomial p q
    let T := fun x => A*J x-B*D x
    let f := fun x => extendZero (fun i => Paper002.closedTrajectory p q θ s r w i ⬝ᵥ x)
    (∀ i ∈ Icc (n-(p+q)) n, |Paper002.closedTrajectory p q θ s r w i ⬝ᵥ a - r i| ≤ U) →
    (polynomialFilter (T v) (extendZero r) n +
      polynomialFilter (D a*J v-J a*D v) (extendZero w) n)^2 ≤
      2*(polynomialFilter (T a) (f v) n)^2 +
      2*((∑ i ∈ range ((T v).natDegree+1), |(T v).coeff i|)*U)^2 := by
  intro A B D J T f hu
  have h := trajectory_direction p q θ a v s r w n hn
  have hh : (T v).natDegree ≤ p+q := by
    have hA : A.natDegree ≤ p := by
      have h' := (lag_degrees p q θ).1
      rw [natDegree_neg] at h'
      exact (natDegree_sub_le _ _).trans (max_le (by simp) h')
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add hA (lag_degrees p q v).2))
      (by rw [mul_comm]; exact natDegree_mul_le.trans (Nat.add_le_add (lag_degrees p q v).1 (lag_degrees p q θ).2)))
  have he : |polynomialFilter (T v) (f a - extendZero r) n| ≤
      (∑ i ∈ range ((T v).natDegree+1), |(T v).coeff i|)*U := by
    rw [polynomial_filter_coefficients,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    have hi' := mem_range.mp hi
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← Int.natCast_sub (show i ≤ n by omega)]
    simpa [f, extendZero] using hu (n-i) (mem_Icc.mpr (by omega))
  rw [map_sub,Pi.sub_apply] at he
  have hx := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hx
  change polynomialFilter (T a) (f v) n - polynomialFilter (T v) (f a) n =
    polynomialFilter (D a*J v-J a*D v) (extendZero w) n at h
  rw [← h]
  linarith only [hx,sq_nonneg (polynomialFilter (T a) (f v) n +
    (polynomialFilter (T v) (f a) n - polynomialFilter (T v) (extendZero r) n))]

-- main.tex 515–519. Variable coefficients and repeated updates over complete windows.
theorem sum_windows (m N : ℕ) (X Y U x z : ℕ → ℝ) (K D : ℝ)
    (hk : 0 ≤ K) (hd : 0 ≤ D)
    (hx : ∀ j < N, X j ≤ 2*Y j^2 + 2*K*U j^2)
    (hy : ∀ j < N, Y j^2 ≤ K*∑ i ∈ range (m+1), x (m+j-i)^2)
    (hu : ∀ j < N, U j^2 ≤ D*∑ i ∈ range (m+1), z (m+j-i)^2) :
    ∑ j ∈ range N, X j ≤
      2*K*((m:ℝ)+1)*(∑ j ∈ range (m+N), x j^2) +
      2*K*D*((m:ℝ)+1)*(∑ j ∈ range (m+N), z j^2) := by
  have h (y : ℕ → ℝ) : (∑ j ∈ range N, ∑ i ∈ range (m+1), y (m+j-i)^2) ≤
      ((m:ℝ)+1)*(∑ j ∈ range (m+N), y j^2) := by
    rw [sum_comm,show ((m:ℝ)+1)*(∑ j ∈ range (m+N), y j^2) =
      ∑ _i ∈ range (m+1), ∑ j ∈ range (m+N), y j^2 by simp]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    let f := fun j => m+j-i
    have hf : Function.Injective f := by intro a b h; unfold f at h; omega
    rw [← sum_image (f := fun j => y j^2) hf.injOn]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro j hj
    obtain ⟨k,hk',rfl⟩ := mem_image.mp hj
    simp only [mem_range,f] at *
    omega
  have ha := sum_le_sum (s:=range N) (fun j hj => hx j (mem_range.mp hj))
  have hb := sum_le_sum (s:=range N) (fun j hj => hy j (mem_range.mp hj))
  have hc := sum_le_sum (s:=range N) (fun j hj => hu j (mem_range.mp hj))
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ha
  rw [← mul_sum] at hb hc
  linarith only [ha,hb.trans (mul_le_mul_of_nonneg_left (h x) hk),
    mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left (h z) hd)) hk]
end TAC.Arx
