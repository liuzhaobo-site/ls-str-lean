import TAC.Theta
import TAC.HistoryDirection
import LegacyPaper002.MatrixBounds
namespace TAC.Blocks
open Paper002 Matrix Polynomial Paper002.Moment.BurstWindow
set_option maxHeartbeats 1300000
-- main.tex 395–398. Finite dimensional right inverse on the image of N.
theorem noise_lift (p q : ℕ) (θ : Vec (p+(q+1))) :
    let N := fun x => symbolMap p q θ x - impulseInputPolynomial p q x
    ∃ C : ℝ, 0 < C ∧ ∀ x, ∃ y, N (x-y) = 0 ∧
      coordinateSquare y ≤ C*coordinateSquare (coeffVector (p+q) (N x)) := by
  intro N
  let L : EuclideanSpace ℝ (Fin (p+(q+1))) →ₗ[ℝ] EuclideanSpace ℝ (Fin (p+q+1)) := {
    toFun := fun x => WithLp.toLp 2 (coeffVector (p+q) (N (WithLp.ofLp x)))
    map_add' := by
      intro v w
      ext i
      simp [N,coeffVector,impulseInputPolynomial,map_add,add_mul,Finset.sum_add_distrib]
      ring
    map_smul' := by
      intro c v
      ext i
      simp [N,coeffVector,impulseInputPolynomial,smul_eq_C_mul,mul_assoc,← Finset.mul_sum]
      ring }
  have hs : LinearMap.range L.rangeRestrict = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨R,hr⟩ := LinearMap.exists_rightInverse_of_surjective _ hs
  let T := R.toContinuousLinearMap
  refine ⟨‖T‖^2+1,by positivity,fun x => ?_⟩
  let X := WithLp.toLp 2 x
  let Y := R (L.rangeRestrict X)
  refine ⟨WithLp.ofLp Y,?_,?_⟩
  · have he : L.rangeRestrict Y = L.rangeRestrict X := DFunLike.congr_fun hr (L.rangeRestrict X)
    have he' : L Y = L X := congrArg Subtype.val he
    have h0 : L (X-Y) = 0 := by rw [map_sub,he',sub_self]
    ext i
    by_cases hi : i ≤ p+q
    · exact congrArg (fun a : EuclideanSpace ℝ (Fin (p+q+1)) => WithLp.ofLp a (⟨i,by omega⟩ : Fin (p+q+1))) h0
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_zero]
      exact (natDegree_sub_le _ _).trans_lt (max_lt (lt_of_le_of_lt (symbol_degree p q θ _) (by omega))
        (lt_of_le_of_lt (lag_degrees p q _).2 (by omega)))
  · rw [coordinate_square_euclidean,coordinate_square_euclidean,add_mul,one_mul,← mul_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (L.rangeRestrict X)) 2).trans
      (le_add_of_nonneg_right (sq_nonneg _))

-- main.tex 395–398. Quadratic form of the test bound, without a norm of v.
theorem test_bound (p q : ℕ) (θ : Vec (p+(q+1))) :
    let N := fun x => symbolMap p q θ x - impulseInputPolynomial p q x
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Mat (p+(q+1))) (v : Vec (p+(q+1))) (R : ℝ),
      A.PosDef → 0 ≤ R → (∀ x, energy A x ≤ R*coordinateSquare x) →
      energy A v ≤ R → (∀ x, N x = 0 → (A *ᵥ v) ⬝ᵥ x = 0) →
      ∀ x, (v ⬝ᵥ (A *ᵥ x))^2 ≤ C*R^2*coordinateSquare (coeffVector (p+q) (N x)) := by
  intro N
  obtain ⟨C,hC,hy⟩ := noise_lift p q θ
  refine ⟨C,hC,?_⟩
  intro A v R hA hR hu hv ho x
  obtain ⟨y,he,hb⟩ := hy x
  have hz := ho _ he
  rw [dotProduct_sub,sub_eq_zero] at hz
  have ha : Aᵀ = A := by simpa using hA.1.eq
  have hsym (u : Vec (p+(q+1))) : v ⬝ᵥ (A *ᵥ u) = (A *ᵥ v) ⬝ᵥ u := by
    rw [dotProduct_mulVec,← vecMul_transpose,ha]
  rw [hsym,hz,← hsym]
  have h := inverse_quadratic_cauchy A⁻¹ v y hA.inv
  rw [nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)] at h
  have hn : 0 ≤ energy A y := by simpa [energy] using hA.posSemidef.2 y
  exact h.trans ((mul_le_mul hv ((hu y).trans (mul_le_mul_of_nonneg_left hb hR)) hn hR).trans_eq (by ring))
end TAC.Blocks
