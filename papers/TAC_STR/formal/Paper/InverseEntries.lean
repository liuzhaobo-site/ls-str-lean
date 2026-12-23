import Paper.StrongTrace

set_option autoImplicit false
namespace GramCov
open Matrix RLS

theorem operator_bound_controls_entries {a b : ℕ} (R : Matrix (Fin a) (Fin b) ℝ)
    (M : ℝ) (hM : 0 ≤ M)
    (hR : ∀ x : Vec b, (∑ i, (R *ᵥ x) i ^ 2) ≤ M^2 * ∑ j, x j ^ 2) :
    ∀ i j, |R i j| ≤ M := by
  classical
  intro i j
  have hx := hR (Pi.single j 1)
  simp only [Matrix.mulVec_single_one] at hx
  have he : (∑ k : Fin b, ((Pi.single j 1 : Vec b) k) ^ 2) = (1 : ℝ) := by simp [Pi.single_apply]
  rw [he, mul_one] at hx
  have hi : (R i j)^2 ≤ ∑ k, (R k j)^2 :=
    Finset.single_le_sum (f := fun k : Fin a => (R k j)^2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have hs : |R i j|^2 ≤ M^2 := by simpa only [sq_abs] using hi.trans hx
  nlinarith [abs_nonneg (R i j)]

theorem strong_reference_trace_of_operator {d : ℕ} (A G : Mat d) (hA : A.PosDef)
    (mask : Fin d → Bool) (M : ℝ) (hM : 0 ≤ M)
    (hGA : ∀ x : Vec d, x ⬝ᵥ (G *ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hR : ∀ x : Vec d,
      (∑ i, ((Matrix.diagonal (fun i => if mask i then 1 else 0) * A⁻¹) *ᵥ x) i ^ 2) ≤
        M^2 * ∑ j, x j ^ 2) :
    let P := Matrix.diagonal (fun i => if mask i then (1 : ℝ) else 0)
    let R := P * A⁻¹
    Matrix.trace (R * G * Rᵀ) ≤ (d : ℝ) * M := by
  exact strong_reference_trace A G hA mask M hM hGA
    (fun i => operator_bound_controls_entries _ M hM hR i i)

end GramCov
