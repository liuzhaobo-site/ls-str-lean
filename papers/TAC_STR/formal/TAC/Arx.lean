import Paper.B2Polynomial
import Paper.HardyPerturbation

set_option autoImplicit false
open scoped BigOperators RealInnerProductSpace
open Finset GramCov

namespace TAC.Arx

-- main.tex 332–339. Recover the raw martingale sum from the normalized partial sums.
theorem predictable_abel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ℕ → E) (D : ℕ → ℝ) (n : ℕ) (r : ℝ)
    (h0 : S 0 = 0) (hD : Monotone D) (hpos : 0 ≤ D 0)
    (hs : ∀ j ≤ n, ‖S j‖ ≤ r) :
    ‖∑ i ∈ range n, D (i+1) • (S (i+1) - S i)‖ ≤ 2*r*D n := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (hs 0 (Nat.zero_le _))
  have h : ∀ t ≤ n, ‖(∑ i ∈ range t, D (i+1) • (S (i+1) - S i)) - D t • S t‖ ≤
      r * (D t - D 0) := by
    intro t
    induction t with
    | zero => simp [h0]
    | succ t ih =>
      intro ht
      rw [sum_range_succ, smul_sub, ← add_sub_assoc, sub_right_comm, add_sub_cancel_right,
        show ∀ x : E, x - D (t+1) • S t = (x - D t • S t) - (D (t+1) - D t) • S t by
          intro x; rw [sub_smul]; abel]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hD (Nat.le_succ t)))]
      linarith [ih (by omega), mul_le_mul_of_nonneg_left (hs t (by omega))
        (sub_nonneg.mpr (hD (Nat.le_succ t)))]
  have hn := hpos.trans (hD (Nat.zero_le n))
  refine (norm_le_norm_sub_add _ (D n • S n)).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
  linarith [h n le_rfl, mul_le_mul_of_nonneg_left (hs n le_rfl) hn, mul_nonneg hr hpos]

-- main.tex 339. Only the stopped pointwise error and filter energy enter.
theorem absorb_regressor (P R L C δ : ℝ) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (filter : P ≤ C * (L + R)) (stop : R ≤ δ^2 * P) (small : C * δ^2 ≤ 1/2) :
    P ≤ 2*C*L := by
  linarith [mul_le_mul_of_nonneg_left stop hC, mul_le_mul_of_nonneg_right small hP]

-- main.tex 351–356. Separate absorption after the weighted noise estimate.
theorem absorb_lyapunov (V R V₀ L W C δ : ℝ) (hR : 0 ≤ R)
    (h : V + R/2 ≤ V₀ + W + C*δ^3*(L+R)) (small : C*δ^3 ≤ 1/4) :
    V + R/4 ≤ V₀ + W + C*δ^3*L := by
  linarith [mul_le_mul_of_nonneg_right small hR]

-- main.tex 400–422. Every scalar here is the corresponding projection onto v_t.
theorem test_normal (t : ℕ) (prior current W : ℝ) (φ d ref w : ℕ → ℝ)
    (normal : current = prior + ∑ j ∈ range t, φ j * w (j+1))
    (isolate : ∀ j < t, φ j - d j = ref j + w j)
    (score : t*W = prior + ∑ j ∈ range t, (ref j + w j)*w (j+1)) :
    t*W = current - ∑ j ∈ range t, d j * w (j+1) := by
  rw [normal, score, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun j hj => by rw [← isolate j (mem_range.mp hj), sub_mul]

-- main.tex 464–481. Orthogonal increments give a Hardy proof of the Schur estimate.
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem bessel (u : ℕ → E) (ho : ∀ i j, i < j → ⟪u i, u j⟫ = 0)
    (n : ℕ) (x : E) :
    (∑ i ∈ range n, (⟪u i, x⟫ / ‖u i‖)^2) ≤ ‖x‖^2 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    by_cases hu : u n = 0
    · simpa [hu] using ih x
    let c := ⟪u n, x⟫ / ‖u n‖^2
    have h := ih (x - c • u n)
    have eq : (∑ i ∈ range n, (⟪u i, x - c • u n⟫ / ‖u i‖)^2) =
        ∑ i ∈ range n, (⟪u i, x⟫ / ‖u i‖)^2 := by
      apply sum_congr rfl
      intro i hi
      rw [inner_sub_right, real_inner_smul_right, ho i n (mem_range.mp hi), mul_zero, sub_zero]
    rw [eq, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (u n) x,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
    refine (add_le_add h (le_refl _)).trans ?_
    dsimp [c]
    have hn := norm_ne_zero_iff.mpr hu
    field_simp
    exact le_of_eq (by ring)

theorem gram_hardy (g : ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (hz : g 0 = 0) (hg : ∀ i j, i ≤ j → ⟪g i, g j⟫ = ‖g i‖^2)
    (hb : ∀ i : ℕ, ‖g i‖^2 ≤ C*i) (x : E) (N : ℕ) :
    (∑ t ∈ range N, ⟪g t, x⟫^2/(t:ℝ)^2) ≤ 24*C*‖x‖^2 := by
  let u := fun j => g (j+1) - g j
  have ho : ∀ i j, i < j → ⟪u i, u j⟫ = 0 := by
    intro i j hij
    dsimp [u]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hg _ _ (by omega),
      hg _ _ (by omega), hg _ _ (by omega), hg _ _ (by omega)]
    ring
  have ha : ∀ t : ℕ, (∑ j ∈ range t, ‖u j‖^2) ≤ C*(1+t) := by
    intro t
    have eq : ∀ j, ‖u j‖^2 = ‖g (j+1)‖^2 - ‖g j‖^2 := by
      intro j
      dsimp [u]
      rw [norm_sub_sq_real, real_inner_comm, hg j (j+1) (by omega)]
      ring
    simp only [eq, sum_range_sub (fun j => ‖g j‖^2), hz, norm_zero]
    linarith [hb t]
  let b := fun i => ⟪u i, x⟫ / ‖u i‖
  have H := finite_hardy_energy 1 C le_rfl hC (fun j => ‖u j‖) b ha N
  have he : ∀ t, (∑ j ∈ range t, ‖u j‖*b j) = ⟪g t, x⟫ := by
    intro t
    have eq : ∀ j, ‖u j‖*b j = ⟪g (j+1), x⟫ - ⟪g j, x⟫ := by
      intro j
      rw [← inner_sub_left]
      change ‖u j‖ * (⟪u j, x⟫ / ‖u j‖) = ⟪u j, x⟫
      by_cases h : u j = 0
      · simp [h]
      field_simp [norm_ne_zero_iff.mpr h]
    simp only [eq, sum_range_sub (fun j => ⟪g j, x⟫), hz, inner_zero_left, sub_zero]
  simp only [he] at H
  calc
    _ ≤ 4 * ∑ t ∈ range N, ⟪g t, x⟫^2 / (1+(t:ℝ))^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro t _
      by_cases ht : t = 0
      · simp [ht, hz]
      have hp : (1:ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
      have ht' : (0:ℝ) < t := by linarith
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (show (1+(t:ℝ))^2 ≤ 4*(t:ℝ)^2 by nlinarith)
        (sq_nonneg ⟪g t, x⟫)]
    _ ≤ _ := by
      have hh : (∑ i ∈ range N, b i^2) ≤ ‖x‖^2 := bessel u ho N x
      linarith [mul_le_mul_of_nonneg_left hh hC]
end

-- main.tex 489. Squared score error and lower block bound imply noise accumulation.
theorem cumulative_noise (S : Finset ℕ) (W N E : ℕ → ℝ) (c C D L ℓ δ : ℝ)
    (hℓ : 0 ≤ ℓ)
    (hW : c*ℓ ≤ L + ∑ t ∈ S, (W t)^2)
    (herr : ∀ t ∈ S, |W t| ≤ C * |N t| + δ * E t)
    (hE : (∑ t ∈ S, (E t)^2) ≤ D * ℓ)
    (small : 4*δ^2*D ≤ c) :
    c/2 * ℓ ≤ L + 2*C^2 * ∑ t ∈ S, (N t)^2 := by
  have hh : (∑ t ∈ S, (W t)^2) ≤
      2*C^2 * (∑ t ∈ S, (N t)^2) + 2*δ^2 * ∑ t ∈ S, (E t)^2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro t ht
    have hs := pow_le_pow_left₀ (abs_nonneg _) (herr t ht) 2
    rw [sq_abs] at hs
    have hv := sq_nonneg (C*|N t| - δ*E t)
    rw [sub_sq, mul_pow, sq_abs] at hv
    rw [add_sq, mul_pow, sq_abs] at hs
    linarith
  linarith [mul_le_mul_of_nonneg_left hE (sq_nonneg δ), mul_le_mul_of_nonneg_right small hℓ]

-- main.tex 532–535. N_a = N_(a-θ) since N_θ = 0.
theorem noise_products (A B Aa Ba Av Bv : Polynomial ℝ) :
    B*(Aa*Bv - Ba*Av) =
      Ba*((A-1)*Bv-B*Av) - Bv*((A-1)*(Ba-B)-B*(Aa-(A-1))) := by ring

-- main.tex 545–553. Two-sided estimates for each product, without any gcd condition.
theorem product_separation (q d : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (a b : EuclideanSpace ℝ (Fin q)) (v e : EuclideanSpace ℝ (Fin d)),
    let D := ‖productCoefficients a v - productCoefficients b e‖^2
    c * ‖a‖^2 * ‖v‖^2 ≤ 2*D + 2*C*‖b‖^2*‖e‖^2 ∧
    c * ‖b‖^2 * ‖e‖^2 ≤ 2*D + 2*C*‖a‖^2*‖v‖^2 := by
  obtain ⟨c,C,hc,hC,h⟩ := finite_product_uniform_squared_gain q d
  refine ⟨c,C,hc,hC,?_⟩
  intro a b v e
  dsimp only
  have H (x y : EuclideanSpace ℝ (Fin (q+d))) :
      ‖x‖^2 ≤ 2*‖x-y‖^2 + 2*‖y‖^2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg x) (norm_le_norm_sub_add x y) 2,
      sq_nonneg (‖x-y‖ - ‖y‖)]
  constructor
  · linarith [(h a v).1, (h b e).2, H (productCoefficients a v) (productCoefficients b e)]
  · rw [norm_sub_rev]
    linarith [(h b e).1, (h a v).2, H (productCoefficients b e) (productCoefficients a v)]

-- main.tex 554–558. Quadratic forms applied to an arbitrary direction.
theorem gram_closure (M M₀ R Tn ℓv C δ : ℝ)
    (h0 : M₀ ≤ M)
    (hv : 0 ≤ ℓv)
    (hR : R ≤ C*(M+δ*ℓv)) (hN : Tn ≤ C*(M+δ*ℓv))
    (hdir : ℓv ≤ C*(M+δ*ℓv)) (small : C*δ ≤ 1/2) :
    M₀ + R + Tn + ℓv ≤ (1+6*C)*M := by
  linarith [mul_le_mul_of_nonneg_right small hv]

-- main.tex 561–577. The two possible first exits are both ruled out.
theorem no_first_exit (A h ℓ K δ : ℝ) (hδ : 0 < δ) (hℓ : 0 < ℓ)
    (hh : 0 ≤ h) (smallA : K*δ^2 < 1/4)
    (smallh : K*δ < 1/2) (small4 : K*δ^4 ≤ 1/2)
    (score : A ≤ K*δ^4*ℓ)
    (filter : δ ≤ h → h ≤ K*(δ^2 + δ^4*h)) :
    h < δ ∧ A < δ^2*ℓ/4 := by
  constructor
  · by_contra! he
    linarith [filter he, mul_lt_mul_of_pos_right smallh hδ,
      mul_le_mul_of_nonneg_right small4 hh]
  · linarith [mul_lt_mul_of_pos_right smallA (show 0 < δ^2*ℓ by positivity)]

end TAC.Arx
