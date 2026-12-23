import Paper.EuclideanOperator

set_option autoImplicit false
namespace GramCov
open Matrix
open scoped BigOperators

theorem euclidean_sum_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (x : m → ℝ) (y : n → ℝ) :
    ‖WithLp.toLp 2 (Sum.elim x y)‖^2 = ‖WithLp.toLp 2 x‖^2 + ‖WithLp.toLp 2 y‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  rfl

theorem euclidean_sum_zero_norm {m n : Type*} [Fintype m] [Fintype n]
    (x : m → ℝ) : ‖WithLp.toLp 2 (Sum.elim x (0:n → ℝ))‖ = ‖WithLp.toLp 2 x‖ := by
  have hh := euclidean_sum_norm_sq x (0:n → ℝ)
  simp only [WithLp.toLp_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hh
  nlinarith [norm_nonneg (WithLp.toLp 2 (Sum.elim x (0:n → ℝ))), norm_nonneg (WithLp.toLp 2 x)]

theorem schur_quadratic_identity {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (G : Matrix m m ℝ) (C : Matrix m n ℝ)
    (W : Matrix n n ℝ) (hW : W.PosDef) (x : m → ℝ) :
    let y := -((W⁻¹*Cᵀ) *ᵥ x)
    (Sum.elim x y) ⬝ᵥ (fromBlocks G C Cᵀ W *ᵥ Sum.elim x y) =
      x ⬝ᵥ ((G-C*W⁻¹*Cᵀ) *ᵥ x) := by
  letI := hW.isUnit.invertible
  have hh := Matrix.schur_complement_eq₂₂ G C x (-((W⁻¹*Cᵀ) *ᵥ x)) hW.1
  simpa only [star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.dotProduct_mulVec,
    add_neg_cancel, Matrix.zero_mulVec, dotProduct_zero, zero_add] using hh

theorem schur_quadratic_lower {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (G : Matrix m m ℝ) (C : Matrix m n ℝ)
    (W : Matrix n n ℝ) (hW : W.PosDef) (α δ : ℝ) (hδ : 0 ≤ δ)
    (hB : ∀ (x : m → ℝ) (y : n → ℝ),
      α*‖WithLp.toLp 2 x‖^2 + δ*‖WithLp.toLp 2 y‖^2 ≤
      (Sum.elim x y) ⬝ᵥ (fromBlocks G C Cᵀ W *ᵥ Sum.elim x y)) :
    ∀ x : EuclideanSpace ℝ m,
      α*‖x‖^2 ≤ inner ℝ x (euclideanOperator (G-C*W⁻¹*Cᵀ) x) := by
  intro x
  have hh := hB (WithLp.ofLp x) (-((W⁻¹*Cᵀ) *ᵥ WithLp.ofLp x))
  rw [schur_quadratic_identity G C W hW] at hh
  have hn := mul_nonneg hδ (sq_nonneg ‖WithLp.toLp 2 (-((W⁻¹*Cᵀ) *ᵥ WithLp.ofLp x))‖)
  have hx : WithLp.toLp 2 (WithLp.ofLp x) = x := rfl
  have hi := euclidean_inner_action (G-C*W⁻¹*Cᵀ) (WithLp.ofLp x)
  rw [hx] at hi
  rw [hi]
  change α*‖WithLp.toLp 2 (WithLp.ofLp x)‖^2 ≤ _
  linarith

theorem schur_elimination {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (G : Matrix m m ℝ) (C : Matrix m n ℝ)
    (W : Matrix n n ℝ) (hW : IsUnit W.det) (x : m → ℝ) (y : n → ℝ) :
    (G-C*W⁻¹*Cᵀ) *ᵥ x =
      (G *ᵥ x+C *ᵥ y) - (C*W⁻¹) *ᵥ (Cᵀ *ᵥ x+W *ᵥ y) := by
  simp only [Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  rw [Matrix.mul_assoc C W⁻¹ W, Matrix.nonsing_inv_mul W hW, Matrix.mul_one]
  abel

theorem schur_first_inverse_equation {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (G : Matrix m m ℝ) (C : Matrix m n ℝ)
    (W : Matrix n n ℝ) (hW : IsUnit W.det)
    (hB : IsUnit (fromBlocks G C Cᵀ W).det) (z : m ⊕ n → ℝ) :
    (G-C*W⁻¹*Cᵀ) *ᵥ ((fromBlocks G C Cᵀ W)⁻¹ *ᵥ z) ∘ Sum.inl =
      z ∘ Sum.inl - (C*W⁻¹) *ᵥ (z ∘ Sum.inr) := by
  let v := (fromBlocks G C Cᵀ W)⁻¹ *ᵥ z
  have hh : fromBlocks G C Cᵀ W *ᵥ v = z := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec]
  have ht := congrArg (fun f => f ∘ Sum.inl) hh
  have hw := congrArg (fun f => f ∘ Sum.inr) hh
  simp only [Matrix.fromBlocks_mulVec, Function.comp_def, Sum.elim_inl] at ht
  simp only [Matrix.fromBlocks_mulVec, Function.comp_def, Sum.elim_inr] at hw
  change G *ᵥ (v ∘ Sum.inl) + C *ᵥ (v ∘ Sum.inr) = z ∘ Sum.inl at ht
  change Cᵀ *ᵥ (v ∘ Sum.inl) + W *ᵥ (v ∘ Sum.inr) = z ∘ Sum.inr at hw
  have he := schur_elimination G C W hW (v ∘ Sum.inl) (v ∘ Sum.inr)
  rw [ht, hw] at he
  exact he

theorem euclidean_parts_norm_le {m n : Type*} [Fintype m] [Fintype n]
    (z : m ⊕ n → ℝ) :
    ‖WithLp.toLp 2 (z ∘ Sum.inl)‖ ≤ ‖WithLp.toLp 2 z‖ ∧
      ‖WithLp.toLp 2 (z ∘ Sum.inr)‖ ≤ ‖WithLp.toLp 2 z‖ := by
  have hh := euclidean_sum_norm_sq (z ∘ Sum.inl) (z ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr] at hh
  constructor
  · nlinarith [sq_nonneg ‖WithLp.toLp 2 (z ∘ Sum.inr)‖,
      norm_nonneg (WithLp.toLp 2 (z ∘ Sum.inl)), norm_nonneg (WithLp.toLp 2 z)]
  · nlinarith [sq_nonneg ‖WithLp.toLp 2 (z ∘ Sum.inl)‖,
      norm_nonneg (WithLp.toLp 2 (z ∘ Sum.inr)), norm_nonneg (WithLp.toLp 2 z)]

theorem block_coercive_isUnit {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (G : Matrix m m ℝ) (C : Matrix m n ℝ)
    (W : Matrix n n ℝ) (α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ)
    (hB : ∀ (x : m → ℝ) (y : n → ℝ),
      α*‖WithLp.toLp 2 x‖^2 + δ*‖WithLp.toLp 2 y‖^2 ≤
      (Sum.elim x y) ⬝ᵥ (fromBlocks G C Cᵀ W *ᵥ Sum.elim x y)) :
    IsUnit (fromBlocks G C Cᵀ W).det := by
  apply euclidean_coercive_isUnit _ (min α δ) (lt_min hα hδ)
  intro z
  have hh := hB (WithLp.ofLp z ∘ Sum.inl) (WithLp.ofLp z ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr] at hh
  have hs := euclidean_sum_norm_sq (WithLp.ofLp z ∘ Sum.inl) (WithLp.ofLp z ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr] at hs
  rw [← euclidean_inner_action] at hh
  have h1 := mul_le_mul_of_nonneg_right (min_le_left α δ)
    (sq_nonneg ‖WithLp.toLp 2 (WithLp.ofLp z ∘ Sum.inl)‖)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right α δ)
    (sq_nonneg ‖WithLp.toLp 2 (WithLp.ofLp z ∘ Sum.inr)‖)
  change α*‖WithLp.toLp 2 (WithLp.ofLp z ∘ Sum.inl)‖^2 +
    δ*‖WithLp.toLp 2 (WithLp.ofLp z ∘ Sum.inr)‖^2 ≤ inner ℝ z (euclideanOperator (fromBlocks G C Cᵀ W) z) at hh
  change ‖z‖^2 = _ at hs
  calc
    (min α δ)*‖z‖^2 = (min α δ)*‖WithLp.toLp 2 (WithLp.ofLp z ∘ Sum.inl)‖^2 +
      (min α δ)*‖WithLp.toLp 2 (WithLp.ofLp z ∘ Sum.inr)‖^2 := by rw [hs]; ring
    _ ≤ _ := (add_le_add h1 h2).trans hh

set_option maxHeartbeats 800000 in
theorem projected_block_inverse_bound {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (G : Matrix m m ℝ) (C : Matrix m n ℝ)
    (W : Matrix n n ℝ) (hW : W.PosDef) (α δ K : ℝ) (hα : 0 < α) (hδ : 0 < δ)
    (hB : ∀ (x : m → ℝ) (y : n → ℝ),
      α*‖WithLp.toLp 2 x‖^2 + δ*‖WithLp.toLp 2 y‖^2 ≤
      (Sum.elim x y) ⬝ᵥ (fromBlocks G C Cᵀ W *ᵥ Sum.elim x y))
    (hC : ‖euclideanOperator (C*W⁻¹)‖ ≤ K) :
    ‖euclideanOperator ((fromBlocks (1:Matrix m m ℝ) (0:Matrix m n ℝ)
      (0:Matrix n m ℝ) (0:Matrix n n ℝ)) * (fromBlocks G C Cᵀ W)⁻¹)‖ ≤ (1+K)/α := by
  have hBu := block_coercive_isUnit G C W α δ hα hδ hB
  have hWu : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  have hS := schur_quadratic_lower G C W hW α δ hδ.le hB
  have hSu := euclidean_coercive_isUnit _ α hα hS
  have hSi := euclidean_inverse_norm_bound _ hSu α hα hS
  have hK : 0 ≤ K := (norm_nonneg _).trans hC
  apply (euclideanOperator ((fromBlocks (1:Matrix m m ℝ) (0:Matrix m n ℝ)
    (0:Matrix n m ℝ) (0:Matrix n n ℝ)) * (fromBlocks G C Cᵀ W)⁻¹)).opNorm_le_bound
      (div_nonneg (by linarith) hα.le)
  intro z
  let v := (fromBlocks G C Cᵀ W)⁻¹ *ᵥ WithLp.ofLp z
  let x := WithLp.ofLp z ∘ Sum.inl
  let y := WithLp.ofLp z ∘ Sum.inr
  let u := v ∘ Sum.inl
  have he := schur_first_inverse_equation G C W hWu hBu (WithLp.ofLp z)
  have hsolve := congrArg (fun r => (G-C*W⁻¹*Cᵀ)⁻¹ *ᵥ r) he
  change (G-C*W⁻¹*Cᵀ)⁻¹ *ᵥ ((G-C*W⁻¹*Cᵀ) *ᵥ u) =
    (G-C*W⁻¹*Cᵀ)⁻¹ *ᵥ (x-(C*W⁻¹) *ᵥ y) at hsolve
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSu, Matrix.one_mulVec] at hsolve
  have hsol : WithLp.toLp 2 u = euclideanOperator (G-C*W⁻¹*Cᵀ)⁻¹
      (WithLp.toLp 2 x-euclideanOperator (C*W⁻¹) (WithLp.toLp 2 y)) := by
    exact congrArg (WithLp.toLp 2) hsolve
  have hp := euclidean_parts_norm_le (WithLp.ofLp z)
  have hcx : ‖euclideanOperator (C*W⁻¹) (WithLp.toLp 2 y)‖ ≤ K*‖WithLp.toLp 2 y‖ :=
    ((euclideanOperator (C*W⁻¹)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  have hu : ‖WithLp.toLp 2 u‖ ≤ ((1+K)/α)*‖z‖ := by
    rw [hsol]
    calc
      _ ≤ ‖euclideanOperator (G-C*W⁻¹*Cᵀ)⁻¹‖ *
        ‖WithLp.toLp 2 x-euclideanOperator (C*W⁻¹) (WithLp.toLp 2 y)‖ :=
          (euclideanOperator (G-C*W⁻¹*Cᵀ)⁻¹).le_opNorm _
      _ ≤ (1/α)*(‖WithLp.toLp 2 x‖+K*‖WithLp.toLp 2 y‖) := by
        apply mul_le_mul hSi _ (norm_nonneg _) (by positivity)
        exact (norm_sub_le _ _).trans (add_le_add le_rfl hcx)
      _ ≤ (1/α)*(‖z‖+K*‖z‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add hp.1 (mul_le_mul_of_nonneg_left hp.2 hK)
      _ = _ := by ring
  have hproj : euclideanOperator ((fromBlocks (1:Matrix m m ℝ) (0:Matrix m n ℝ)
      (0:Matrix n m ℝ) (0:Matrix n n ℝ)) * (fromBlocks G C Cᵀ W)⁻¹) z =
        WithLp.toLp 2 (Sum.elim u (0:n → ℝ)) := by
    change WithLp.toLp 2 (((fromBlocks (1:Matrix m m ℝ) (0:Matrix m n ℝ)
      (0:Matrix n m ℝ) (0:Matrix n n ℝ)) * (fromBlocks G C Cᵀ W)⁻¹) *ᵥ WithLp.ofLp z) = _
    rw [← Matrix.mulVec_mulVec, Matrix.fromBlocks_mulVec]
    simp only [Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    rfl
  rw [hproj, euclidean_sum_zero_norm]
  exact hu

end GramCov
