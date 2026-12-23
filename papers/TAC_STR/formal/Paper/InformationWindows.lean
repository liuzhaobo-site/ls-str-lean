import Paper.AnalyticSchur

set_option autoImplicit false
namespace GramCov
open Matrix
open scoped BigOperators

theorem scaled_young_product (c u v : ℝ) (hc : 0<c) :
    2*u*v ≤ (c/2)*u^2+(2/c)*v^2 := by
  apply (mul_le_mul_right hc).mp
  field_simp
  nlinarith [sq_nonneg (c*u-2*v)]

theorem block_cross_form_bound {m d : ℕ} (C : Matrix (Fin m) (Fin d) ℝ)
    (K a : ℝ) (ha : 0 ≤ a) (hC : ‖euclideanOperator C‖ ≤ K*Real.sqrt a)
    (x : Fin m → ℝ) (y : Fin d → ℝ) :
    |x ⬝ᵥ (C *ᵥ y)| ≤ K*Real.sqrt a*‖WithLp.toLp 2 x‖*‖WithLp.toLp 2 y‖ := by
  have hi : inner ℝ (WithLp.toLp 2 x) (euclideanOperator C (WithLp.toLp 2 y)) =
      x ⬝ᵥ (C *ᵥ y) := by
    rw [euclidean_operator_apply,EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial,dotProduct_comm]
  rw [← hi]
  have hh : ‖inner ℝ (WithLp.toLp 2 x) (euclideanOperator C (WithLp.toLp 2 y))‖ ≤
      ‖WithLp.toLp 2 x‖*‖euclideanOperator C (WithLp.toLp 2 y)‖ := norm_inner_le_norm _ _
  rw [Real.norm_eq_abs] at hh
  calc
    _ ≤ ‖WithLp.toLp 2 x‖*(‖euclideanOperator C‖*‖WithLp.toLp 2 y‖) :=
      hh.trans (mul_le_mul_of_nonneg_left ((euclideanOperator C).le_opNorm _) (norm_nonneg _))
    _ ≤ ‖WithLp.toLp 2 x‖*((K*Real.sqrt a)*‖WithLp.toLp 2 y‖) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

theorem block_information_young_bounds {m d : ℕ}
    (G : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (c K a : ℝ) (hc : 0<c) (ha : 0 ≤ a)
    (hG : ∀ x : Fin m → ℝ, c*‖WithLp.toLp 2 x‖^2 ≤ x ⬝ᵥ (G *ᵥ x))
    (hW : ∀ y : Fin d → ℝ, c*a*‖WithLp.toLp 2 y‖^2 ≤ y ⬝ᵥ (W *ᵥ y))
    (hC : ‖euclideanOperator C‖ ≤ K*Real.sqrt a) :
    ∀ (x : Fin m → ℝ) (y : Fin d → ℝ),
      (c/2)*‖WithLp.toLp 2 x‖^2-(2*K^2/c)*a*‖WithLp.toLp 2 y‖^2 ≤
        (Sum.elim x y) ⬝ᵥ (fromBlocks G C Cᵀ W *ᵥ Sum.elim x y) ∧
      (c/2)*a*‖WithLp.toLp 2 y‖^2-(2*K^2/c)*‖WithLp.toLp 2 x‖^2 ≤
        (Sum.elim x y) ⬝ᵥ (fromBlocks G C Cᵀ W *ᵥ Sum.elim x y) := by
  intro x y
  have hg := hG x
  have hw := hW y
  have hcross := block_cross_form_bound C K a ha hC x y
  have hlow : -(K*Real.sqrt a*‖WithLp.toLp 2 x‖*‖WithLp.toLp 2 y‖) ≤ x ⬝ᵥ (C *ᵥ y) :=
    (neg_le_neg hcross).trans (neg_abs_le _)
  have he : (Sum.elim x y) ⬝ᵥ (fromBlocks G C Cᵀ W *ᵥ Sum.elim x y) =
      x ⬝ᵥ (G *ᵥ x)+2*(x ⬝ᵥ (C *ᵥ y))+y ⬝ᵥ (W *ᵥ y) := by
    simp only [Matrix.fromBlocks_mulVec,Function.comp_def,Sum.elim_inl,Sum.elim_inr,
      sumElim_dotProduct_sumElim,dotProduct_add]
    have ht : y ⬝ᵥ (Cᵀ *ᵥ x) = x ⬝ᵥ (C *ᵥ y) := by
      rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.transpose_transpose,dotProduct_comm]
    rw [ht]
    ring
  rw [he]
  have hs := Real.sq_sqrt ha
  have h1 := scaled_young_product c ‖WithLp.toLp 2 x‖ (K*Real.sqrt a*‖WithLp.toLp 2 y‖) hc
  have h2 := scaled_young_product c (Real.sqrt a*‖WithLp.toLp 2 y‖) (K*‖WithLp.toLp 2 x‖) hc
  simp only [mul_pow,hs] at h1 h2
  have he1 : (2/c)*(K^2*a*‖WithLp.toLp 2 y‖^2) =
      (2*K^2/c)*a*‖WithLp.toLp 2 y‖^2 := by ring
  have he2 : (2/c)*(K^2*‖WithLp.toLp 2 x‖^2) = (2*K^2/c)*‖WithLp.toLp 2 x‖^2 := by ring
  rw [he1] at h1
  rw [he2] at h2
  constructor <;> nlinarith [mul_nonneg (le_of_lt hc) (sq_nonneg ‖WithLp.toLp 2 x‖),
    mul_nonneg (mul_nonneg (le_of_lt hc) ha) (sq_nonneg ‖WithLp.toLp 2 y‖)]

theorem two_window_sum_lower (q a : ℕ → ℝ) (α β B X Y θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hq : ∀ t, 0 ≤ q t)
    (hfirst : ∀ t, α*X-B*a t*Y ≤ q t)
    (hsecond : ∀ t, β*a t*Y-B*X ≤ q t)
    (M N : ℕ) (hMN : M ≤ N) :
    (θ*α*(N:ℝ)-(1-θ)*B*(M:ℝ))*X +
      ((1-θ)*β*(∑ t ∈ Finset.range M, a t)-θ*B*(∑ t ∈ Finset.range N, a t))*Y ≤
      ∑ t ∈ Finset.range N, q t := by
  have h1 := Finset.sum_le_sum (s:=Finset.range N) (fun t _ => hfirst t)
  have h2 := Finset.sum_le_sum (s:=Finset.range M) (fun t _ => hsecond t)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h1 h2
  simp only [← Finset.sum_mul,← Finset.mul_sum] at h1 h2
  have hpre : (∑ t ∈ Finset.range M, q t) ≤ ∑ t ∈ Finset.range N, q t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) (fun t _ _ => hq t)
  have hc1 := mul_le_mul_of_nonneg_left h1 hθ0
  have hc2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hθ1)
  have hc3 := mul_le_mul_of_nonneg_left hpre (sub_nonneg.mpr hθ1)
  nlinarith

theorem two_window_block_information {m d : ℕ}
    (G : ℕ → Matrix (Fin m) (Fin m) ℝ) (C : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (W : ℕ → Matrix (Fin d) (Fin d) ℝ) (a : ℕ → ℝ) (c K θ : ℝ)
    (hc : 0<c) (ha : ∀ t, 0 ≤ a t) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hQ : ∀ t, (fromBlocks (G t) (C t) (C t)ᵀ (W t)).PosSemidef)
    (hG : ∀ t (x : Fin m → ℝ), c*‖WithLp.toLp 2 x‖^2 ≤ x ⬝ᵥ (G t *ᵥ x))
    (hW : ∀ t (y : Fin d → ℝ), c*a t*‖WithLp.toLp 2 y‖^2 ≤ y ⬝ᵥ (W t *ᵥ y))
    (hC : ∀ t, ‖euclideanOperator (C t)‖ ≤ K*Real.sqrt (a t))
    (M N : ℕ) (hMN : M ≤ N) (x : Fin m → ℝ) (y : Fin d → ℝ) :
    (θ*(c/2)*(N:ℝ)-(1-θ)*(2*K^2/c)*(M:ℝ))*‖WithLp.toLp 2 x‖^2 +
      ((1-θ)*(c/2)*(∑ t ∈ Finset.range M, a t)-θ*(2*K^2/c)*(∑ t ∈ Finset.range N, a t))*
        ‖WithLp.toLp 2 y‖^2 ≤
      ∑ t ∈ Finset.range N,
        (Sum.elim x y) ⬝ᵥ (fromBlocks (G t) (C t) (C t)ᵀ (W t) *ᵥ Sum.elim x y) := by
  have hh (t : ℕ) := block_information_young_bounds (G t) (C t) (W t) c K (a t)
    hc (ha t) (hG t) (hW t) (hC t) x y
  exact two_window_sum_lower _ a (c/2) (c/2) (2*K^2/c) (‖WithLp.toLp 2 x‖^2)
    (‖WithLp.toLp 2 y‖^2) θ hθ0 hθ1 (fun t => by simpa only [star_trivial] using (hQ t).2 (Sum.elim x y))
    (fun t => (hh t).1) (fun t => (hh t).2) M N hMN

theorem information_weights_exist (α β B U l : ℝ) (hα : 0<α) (hβ : 0<β)
    (hB : 0 ≤ B) (hU : 0 ≤ U) (hl : 0<l) :
    ∃ θ ρ : ℝ, 0<θ ∧ θ ≤ 1 ∧ 0<ρ ∧
      θ*α/2 ≤ θ*α-(1-θ)*B*ρ ∧
      (1-θ)*β*l-θ*B*U = β*l/2 := by
  let θ := β*l/(2*(β*l+B*U))
  have hbl : 0<β*l := mul_pos hβ hl
  have hden : 0<2*(β*l+B*U) := by positivity
  have ht : 0<θ := div_pos hbl hden
  have htHalf : θ ≤ 1/2 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_nonneg hB hU]
  let ρ := θ*α/(2*(B+1))
  have hρ : 0<ρ := div_pos (mul_pos ht hα) (by positivity)
  have he : (1-θ)*β*l-θ*B*U = β*l/2 := by
    dsimp [θ]
    field_simp
    ring
  have hBρ : B*ρ ≤ θ*α/2 := by
    dsimp [ρ]
    have hd : 0<2*(B+1) := by positivity
    apply (mul_le_mul_right hd).mp
    field_simp
    nlinarith [mul_nonneg ht.le hα.le]
  refine ⟨θ,ρ,ht,by linarith,hρ,?_,he⟩
  have hh := mul_le_mul_of_nonneg_right (show 1-θ ≤ 1 by linarith) (mul_nonneg hB hρ.le)
  nlinarith

end GramCov
