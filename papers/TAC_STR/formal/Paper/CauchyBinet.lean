import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace GramCov
open Matrix Equiv
open scoped BigOperators

theorem rectangular_det_expansion {n α R : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [CommRing R] (A : Matrix n α R) (B : Matrix α n R) :
    (A*B).det = ∑ f : n → α, (∏ i, A i (f i)) * (B.submatrix f id).det := by
  classical
  have he : A*B = fun i => ∑ a, A i a • B a := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [he]
  change (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).toMultilinearMap
    (fun i => ∑ a, A i a • B a) = _
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro f hf
  exact Matrix.det_mul_column (fun i => A i (f i)) (B.submatrix f id)

theorem ordered_cauchy_binet {n α R : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [CommRing R] (A : Matrix n α R) (B : Matrix α n R) :
    (∑ f : n → α, (A.submatrix id f).det * (B.submatrix f id).det) =
      ((Fintype.card n).factorial : R) * (A*B).det := by
  classical
  calc
    (∑ f : n → α, (A.submatrix id f).det * (B.submatrix f id).det) =
      ∑ f : n → α, ∑ σ : Perm n,
        (↑↑(Perm.sign σ):R) * (∏ i, A (σ i) (f i)) * (B.submatrix f id).det := by
          apply Finset.sum_congr rfl
          intro f hf
          rw [Matrix.det_apply', Finset.sum_mul]
          rfl
    _ = ∑ σ : Perm n, ∑ f : n → α,
        (↑↑(Perm.sign σ):R) * (∏ i, A (σ i) (f i)) * (B.submatrix f id).det := Finset.sum_comm
    _ = ∑ _σ : Perm n, (A*B).det := by
      apply Finset.sum_congr rfl
      intro σ hσ
      let e : (n → α) ≃ (n → α) := Equiv.arrowCongr σ.symm (Equiv.refl α)
      rw [← e.sum_comp]
      rw [rectangular_det_expansion A B]
      apply Finset.sum_congr rfl
      intro f hf
      have hprod : (∏ i, A (σ i) ((e f) i)) = ∏ i, A i (f i) := by
        change (∏ i, A (σ i) (f (σ i))) = _
        exact Equiv.prod_comp σ (fun i => A i (f i))
      have hdet : (B.submatrix (e f) id).det =
          (↑↑(Perm.sign σ):R) * (B.submatrix f id).det := by
        exact Matrix.det_permute σ (B.submatrix f id)
      have hsign : (↑↑(Perm.sign σ):R) * (↑↑(Perm.sign σ):R) = 1 := by
        have hz := congrArg (fun u : ℤˣ => ((u:ℤ):R)) (Int.units_mul_self (Perm.sign σ))
        simpa only [Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one] using hz
      rw [hprod, hdet]
      calc
        _ = ((↑↑(Perm.sign σ):R) * (↑↑(Perm.sign σ):R)) *
            ((∏ i, A i (f i)) * (B.submatrix f id).det) := by ring
        _ = _ := by rw [hsign, one_mul]
    _ = _ := by simp [Fintype.card_perm]

end GramCov
