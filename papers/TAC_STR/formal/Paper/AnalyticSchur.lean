import Paper.PerturbedRegression
import Paper.SchurInverse
import Paper.AnalyticRealBridge
import Mathlib.Data.Real.StarOrdered

set_option autoImplicit false
namespace GramCov
open Matrix MeasureTheory
open scoped BigOperators

noncomputable def strongProjection (m n : Type*) [DecidableEq m] : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  fromBlocks (1:Matrix m m ℝ) (0:Matrix m n ℝ) (0:Matrix n m ℝ) (0:Matrix n n ℝ)

noncomputable def weakProjection (m n : Type*) [DecidableEq n] : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  fromBlocks (0:Matrix m m ℝ) (0:Matrix m n ℝ) (0:Matrix n m ℝ) (1:Matrix n n ℝ)

theorem reference_sum_positive {ι : Type*} [Fintype ι] (r : ℕ → ι → ℝ) (T : ℕ) :
    (∑ j ∈ Finset.range T, vecMulVec (r j) (r j)).PosSemidef := by
  induction T with
  | zero => simpa using (Matrix.PosSemidef.zero : (0:Matrix ι ι ℝ).PosSemidef)
  | succ T ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (by simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (r T))

theorem source_block_domination {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (G : Matrix m m ℝ) (C : Matrix m n ℝ)
    (W : Matrix n n ℝ) (M₀ A : Matrix (m ⊕ n) (m ⊕ n) ℝ) (L t a : ℝ)
    (hM : (M₀-L • (1:Matrix (m ⊕ n) (m ⊕ n) ℝ)).PosSemidef) (hA : A.PosSemidef)
    (hdef : fromBlocks G C Cᵀ W = M₀+t • strongProjection m n+A+a • weakProjection m n) :
    (fromBlocks G C Cᵀ W - fromBlocks ((L+t) • (1:Matrix m m ℝ)) (0:Matrix m n ℝ)
      (0:Matrix n m ℝ) ((L+a) • (1:Matrix n n ℝ))).PosSemidef := by
  rw [hdef]
  have he : M₀+t • strongProjection m n+A+a • weakProjection m n -
      fromBlocks ((L+t) • (1:Matrix m m ℝ)) (0:Matrix m n ℝ)
        (0:Matrix n m ℝ) ((L+a) • (1:Matrix n n ℝ)) =
      (M₀-L • (1:Matrix (m ⊕ n) (m ⊕ n) ℝ))+A := by
    ext i j
    cases i <;> cases j <;>
      simp [strongProjection, weakProjection, Matrix.fromBlocks, Matrix.one_apply] <;>
      split_ifs <;> ring
  rw [he]
  exact hM.add hA

theorem block_domination_quadratic {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (G : Matrix m m ℝ) (C : Matrix m n ℝ)
    (W : Matrix n n ℝ) (α δ : ℝ)
    (hB : (fromBlocks G C Cᵀ W - fromBlocks (α • (1:Matrix m m ℝ)) (0:Matrix m n ℝ)
      (0:Matrix n m ℝ) (δ • (1:Matrix n n ℝ))).PosSemidef) :
    ∀ (x : m → ℝ) (y : n → ℝ),
      α*‖WithLp.toLp 2 x‖^2 + δ*‖WithLp.toLp 2 y‖^2 ≤
      (Sum.elim x y) ⬝ᵥ (fromBlocks G C Cᵀ W *ᵥ Sum.elim x y) := by
  intro x y
  have hh := hB.2 (Sum.elim x y)
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.fromBlocks_mulVec,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim, dotProduct_smul,
    smul_eq_mul] at hh
  have hx : x ⬝ᵥ x = ‖WithLp.toLp 2 x‖^2 := by
    simpa only [Matrix.one_mulVec, euclidean_operator_one, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq] using (euclidean_inner_action (1:Matrix _ _ ℝ) x).symm
  have hy : y ⬝ᵥ y = ‖WithLp.toLp 2 y‖^2 := by
    simpa only [Matrix.one_mulVec, euclidean_operator_one, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq] using (euclidean_inner_action (1:Matrix _ _ ℝ) y).symm
  rw [hx, hy] at hh
  have hfull : (Sum.elim x y) ⬝ᵥ (fromBlocks G C Cᵀ W *ᵥ Sum.elim x y) =
      x ⬝ᵥ (G *ᵥ x+C *ᵥ y)+y ⬝ᵥ (Cᵀ *ᵥ x+W *ᵥ y) := by
    simp only [Matrix.fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
      sumElim_dotProduct_sumElim]
  rw [hfull]
  linarith

theorem weak_block_positive {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (G : Matrix m m ℝ) (C : Matrix m n ℝ)
    (W : Matrix n n ℝ) (α δ : ℝ) (hδ : 0 < δ)
    (hB : (fromBlocks G C Cᵀ W - fromBlocks (α • (1:Matrix m m ℝ)) (0:Matrix m n ℝ)
      (0:Matrix n m ℝ) (δ • (1:Matrix n n ℝ))).PosSemidef) : W.PosDef := by
  have hw : (W-δ • (1:Matrix n n ℝ)).PosSemidef := by
    convert hB.submatrix Sum.inr using 1
  have hp := ((Matrix.PosDef.one : (1:Matrix n n ℝ).PosDef).smul hδ).add_posSemidef hw
  convert hp using 1
  abel

theorem weak_block_lower {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (G : Matrix m m ℝ) (C : Matrix m n ℝ)
    (W : Matrix n n ℝ) (α δ : ℝ)
    (hB : ∀ (x : m → ℝ) (y : n → ℝ),
      α*‖WithLp.toLp 2 x‖^2 + δ*‖WithLp.toLp 2 y‖^2 ≤
      (Sum.elim x y) ⬝ᵥ (fromBlocks G C Cᵀ W *ᵥ Sum.elim x y)) :
    ∀ x : EuclideanSpace ℝ n, δ*‖x‖^2 ≤ inner ℝ x (euclideanOperator W x) := by
  intro x
  have hh := hB 0 (WithLp.ofLp x)
  simp only [WithLp.toLp_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add,
    Matrix.fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    Matrix.mulVec_zero, zero_add, sumElim_dotProduct_sumElim, zero_dotProduct] at hh
  have he := euclidean_inner_action W (WithLp.ofLp x)
  rw [← he] at hh
  exact hh

set_option maxHeartbeats 800000 in
theorem analytic_filter_schur_bound_positive_scale {m d : ℕ} {Ω : Type*} [Nonempty Ω]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (z : Ω → ℂ)
    (hzm : Measurable z) (hz : ∀ x, ‖z x‖ ≤ 1) (T : Fin m → ℂ → ℂ)
    (R r B : ℝ) (hr : 1 < r) (hrR : r < R)
    (hT : ∀ s, DifferentiableOn ℂ (T s) (Metric.ball 0 R))
    (hB : 0 ≤ B) (hTB : ∀ s ζ, ζ ∈ Metric.sphere (0:ℂ) r → ‖T s ζ‖ ≤ B)
    (G : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin d) ℝ)
    (W W₀ E : Matrix (Fin d) (Fin d) ℝ) (C₀ Z D : Matrix (Fin m) (Fin d) ℝ)
    (M₀ : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) ℝ)
    (v : ℕ → Fin m ⊕ Fin d → ℝ) (time : ℕ) (L a H K₀ : ℝ)
    (hL : 0 < L) (ha : 0 ≤ a) (hH : H ≤ L/2)
    (hM : (M₀-L • (1:Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) ℝ)).PosSemidef)
    (hblock : fromBlocks G C Cᵀ W = M₀+(time:ℝ) • strongProjection (Fin m) (Fin d) +
      (∑ j ∈ Finset.range time, vecMulVec (v j) (v j))+a • weakProjection (Fin m) (Fin d))
    (hWdef : W = W₀+a • (1:Matrix (Fin d) (Fin d) ℝ)+E)
    (hCdef : C = C₀+Z+D)
    (hE : ‖euclideanOperator E‖+‖euclideanOperator D‖ ≤ H)
    (hZ : ‖euclideanOperator Z‖ ≤ K₀*L)
    (hmapW : W₀.map (algebraMap ℝ ℂ) = measuredGram μ z)
    (hmapC : C₀.map (algebraMap ℝ ℂ) = measuredCross μ z T) :
    ‖euclideanOperator (strongProjection (Fin m) (Fin d) * (fromBlocks G C Cᵀ W)⁻¹)‖ ≤
      (1+(2*(Real.sqrt ((m:ℝ)*(d:ℝ)) *
        (r * (B * ((((d+1:ℕ):ℝ)*r^d*2^d)/(r-1)^d))))+K₀+1/2))/(L+(time:ℝ)) := by
  have hδ : 0 < L+a := by linarith
  have hα : 0 < L+(time:ℝ) := by positivity
  have hdom := source_block_domination G C W M₀ _ L (time:ℝ) a hM
    (reference_sum_positive v time) hblock
  have hquad := block_domination_quadratic G C W (L+(time:ℝ)) (L+a) hdom
  have hWp := weak_block_positive G C W (L+(time:ℝ)) (L+a) hδ hdom
  have hWunit : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hWp.isUnit
  have hWlower := weak_block_lower G C W (L+(time:ℝ)) (L+a) hquad
  have hi := euclidean_inverse_norm_bound W hWunit (L+a) hδ hWlower
  have hEw : ‖euclideanOperator E‖ ≤ H := by linarith [norm_nonneg (euclideanOperator D)]
  have hW₀lower := weak_moment_coercive W W₀ E a L H hWdef hEw hWlower
  have hW₀unit : IsUnit W₀.det := euclidean_coercive_isUnit W₀ (L-H) (by linarith) hW₀lower
  have hreg := analytic_real_regression_norm_bound μ z hzm hz T R r B hr hrR hT hB hTB
    W₀ C₀ hW₀unit hmapW hmapC
  have hpert := perturbed_regression_norm_bound W W₀ E C₀ Z D a L H _ K₀
    hL ha hH hWunit hW₀unit hWdef hE hZ hreg hi
  rw [← hCdef] at hpert
  exact projected_block_inverse_bound G C W hWp (L+(time:ℝ)) (L+a) _ hα hδ hquad hpert

end GramCov
