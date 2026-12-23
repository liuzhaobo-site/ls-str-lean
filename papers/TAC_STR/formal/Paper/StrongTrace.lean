import Paper.GramInverse

set_option autoImplicit false

namespace GramCov
open Matrix RLS

theorem trace_of_quadratic_mono {d : ℕ} (A B : Mat d)
    (h : ∀ x : Vec d, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) :
    Matrix.trace A ≤ Matrix.trace B := by
  apply Finset.sum_le_sum
  intro i _
  have hi := h (Pi.single i 1)
  simpa only [Matrix.mulVec_single_one, single_one_dotProduct] using hi

theorem sandwich_quadratic_mono {a d : ℕ} (R : Matrix (Fin a) (Fin d) ℝ)
    (G A : Mat d) (h : ∀ x : Vec d, x ⬝ᵥ (G *ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    ∀ y : Vec a, y ⬝ᵥ ((R * G * Rᵀ) *ᵥ y) ≤ y ⬝ᵥ ((R * A * Rᵀ) *ᵥ y) := by
  intro y
  have hy := h (Rᵀ *ᵥ y)
  have he (B : Mat d) : y ⬝ᵥ ((R * B * Rᵀ) *ᵥ y) = (Rᵀ *ᵥ y) ⬝ᵥ (B *ᵥ (Rᵀ *ᵥ y)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simpa only [he] using hy

theorem strong_reference_trace {d : ℕ} (A G : Mat d) (hA : A.PosDef)
    (mask : Fin d → Bool) (M : ℝ) (hM : 0 ≤ M)
    (hGA : ∀ x : Vec d, x ⬝ᵥ (G *ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hdiag : ∀ i, |(diagonal (fun i => if mask i then (1 : ℝ) else 0) * A⁻¹) i i| ≤ M) :
    let P := diagonal (fun i => if mask i then (1 : ℝ) else 0)
    let R := P * A⁻¹
    Matrix.trace (R * G * Rᵀ) ≤ (d : ℝ) * M := by
  dsimp only
  let P : Mat d := diagonal (fun i => if mask i then 1 else 0)
  let R : Mat d := P * A⁻¹
  have hP : Pᵀ = P := Matrix.diagonal_transpose _
  have hI : (A⁻¹)ᵀ = A⁻¹ := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.inv.1
  have hRA : R * A * Rᵀ = R * P := by
    calc
      _ = P * (A⁻¹ * A) * A⁻¹ * P := by
        simp only [R, Matrix.transpose_mul, hP, hI, Matrix.mul_assoc]
      _ = R * P := by
        rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (ne_of_gt hA.det_pos)), Matrix.mul_one]
  have h := trace_of_quadratic_mono _ _ (sandwich_quadratic_mono R G A hGA)
  rw [hRA] at h
  apply h.trans
  change (∑ i, (R * P) i i) ≤ _
  calc
    _ ≤ ∑ _ : Fin d, M := by
      apply Finset.sum_le_sum
      intro i _
      simp only [P, Matrix.mul_diagonal]
      cases hmask : mask i
      · simpa only [hmask, Bool.false_eq_true, if_false, mul_zero] using hM
      · simpa only [hmask, if_true, mul_one] using (le_abs_self (R i i)).trans (hdiag i)
    _ = _ := by simp

end GramCov
