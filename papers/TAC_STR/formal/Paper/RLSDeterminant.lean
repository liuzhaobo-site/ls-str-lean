import Paper.RLS
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false
namespace GramCov.RLS
open Matrix Real
open scoped BigOperators

theorem information_next_determinant {d : ℕ} (M : Mat d) (φ : Vec d) (hM : M.PosDef) :
    (informationNext M φ).det=M.det*(1+leverage M φ) := by
  classical
  have h := Matrix.det_add_replicateCol_mul_replicateRow (ι := Unit)
    (isUnit_iff_ne_zero.mpr (ne_of_gt hM.det_pos)) φ φ
  rw [← Matrix.vecMulVec_eq Unit] at h
  rw [Matrix.mul_assoc,← Matrix.replicateCol_mulVec] at h
  have he : (1+Matrix.replicateRow Unit φ * Matrix.replicateCol Unit (M⁻¹ *ᵥ φ)).det=1+leverage M φ := by
    rw [Matrix.det_unique]
    rfl
  rw [he] at h
  exact h

theorem leverage_ratio_log_increment {d : ℕ} (M : Mat d) (φ : Vec d) (hM : M.PosDef) :
    leverage M φ/(1+leverage M φ)≤Real.log (informationNext M φ).det-Real.log M.det := by
  have hp := denominator_positive M φ hM
  have h := Real.one_sub_inv_le_log_of_pos hp
  have he : leverage M φ/(1+leverage M φ)=1-(1+leverage M φ)⁻¹ := by
    field_simp
    ring
  rw [information_next_determinant M φ hM,Real.log_mul (ne_of_gt hM.det_pos) (ne_of_gt hp)]
  rw [he]
  linarith

theorem leverage_sum_log_determinant {d : ℕ} (M₀ : Mat d) (φ : ℕ → Vec d)
    (hM : M₀.PosDef) (n : ℕ) :
    (∑ j ∈ Finset.range n,leverage (information M₀ φ j) (φ j)/(1+leverage (information M₀ φ j) (φ j)))≤
      Real.log ((information M₀ φ n).det/M₀.det) := by
  have hstep (j : ℕ) := leverage_ratio_log_increment (information M₀ φ j) (φ j)
    (information_positive_all M₀ φ hM j)
  have hsum : (∑ j ∈ Finset.range n,leverage (information M₀ φ j) (φ j)/(1+leverage (information M₀ φ j) (φ j)))≤
      Real.log (information M₀ φ n).det-Real.log M₀.det := by
    induction n with
    | zero => simp [information]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hn := hstep n
      rw [← information_successor] at hn
      linarith
  rwa [Real.log_div (ne_of_gt (information_positive_all M₀ φ hM n).det_pos) (ne_of_gt hM.det_pos)]

end GramCov.RLS
