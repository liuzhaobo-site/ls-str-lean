import Paper.GramInverse
import Paper.PerturbationSeries

set_option autoImplicit false
namespace GramCov
open Matrix RLS

theorem finite_cross_energy_bound {I : Type*} [Fintype I] {b d : ℕ}
    (z : I → Vec b) (v : I → Vec d) (e : Vec d) :
    (∑ r, (referenceCross z v *ᵥ e) r ^ 2) ≤
      (∑ j, ∑ r, z j r ^ 2) * (e ⬝ᵥ (referenceGram v *ᵥ e)) := by
  classical
  rw [cross_action, reference_gram_quadratic]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    _ ≤ ∑ r, (∑ j, z j r ^ 2) * ∑ j, (v j ⬝ᵥ e) ^ 2 := by
      apply Finset.sum_le_sum
      intro r _
      simpa only [mul_comm] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => z j r) (fun j => v j ⬝ᵥ e)
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_comm]

theorem second_perturbation_sum_bound {a b d : ℕ}
    (L H D M K₁ K₂ : ℝ) (hL : 1 ≤ L) (hH : L ≤ H) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (τ : WithTop ℕ) (z : ℕ → Vec b) (v : ℕ → Vec d) (e : ℕ → Vec d)
    (R : ℕ → Matrix (Fin a) (Fin b) ℝ)
    (hR : ∀ n : ℕ, (n : WithTop ℕ) < τ → ∀ y : Vec b,
      (∑ i, (R n *ᵥ y) i ^ 2) ≤ M / (L+n)^2 * ∑ j, y j ^ 2)
    (hz : ∀ n : ℕ, (n : WithTop ℕ) < τ →
      (∑ j : Fin n, ∑ r, z j.val r ^ 2) ≤ K₁ * (D + Real.log (1 + (n : ℝ) / H)))
    (hv : ∀ n : ℕ, (n : WithTop ℕ) < τ → e n ⬝ᵥ
      (referenceGram (fun j : Fin n => v j.val) *ᵥ e n) ≤ K₂ * (D + Real.log (1 + (n : ℝ) / H))) :
    let u := fun n : ℕ => if (n : WithTop ℕ) < τ then
      ∑ i, (R n *ᵥ (referenceCross (fun j : Fin n => z j.val)
        (fun j : Fin n => v j.val) *ᵥ e n)) i ^ 2 else 0
    Summable u ∧ (∑' n, u n) ≤ 12 * (M * K₁ * K₂) * (D + 1)^2 / L := by
  classical
  let u := fun n : ℕ => if (n : WithTop ℕ) < τ then
      ∑ i, (R n *ᵥ (referenceCross (fun j : Fin n => z j.val)
        (fun j : Fin n => v j.val) *ᵥ e n)) i ^ 2 else 0
  let w := fun n : ℕ => (D + Real.log (1 + (n : ℝ) / H))^2 / (L + n)^2
  have hHp : 0 < H := lt_of_lt_of_le (by linarith : 0 < L) hH
  have hun (n : ℕ) : 0 ≤ u n := by
    dsimp [u]
    split_ifs
    · exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
    · rfl
  have hcoeff : 0 ≤ M * K₁ * K₂ := mul_nonneg (mul_nonneg hM hK₁) hK₂
  have hb (n : ℕ) : u n ≤ (M * K₁ * K₂) * w n := by
    by_cases ht : (n : WithTop ℕ) < τ
    · dsimp [u]
      rw [if_pos ht]
      have henergy := finite_cross_energy_bound (fun j : Fin n => z j.val)
        (fun j : Fin n => v j.val) (e n)
      have hV : 0 ≤ e n ⬝ᵥ (referenceGram (fun j : Fin n => v j.val) *ᵥ e n) := by
        rw [reference_gram_quadratic]
        exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
      have hlog : 0 ≤ D + Real.log (1 + (n : ℝ) / H) :=
        add_nonneg hD (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
      have hprod := mul_le_mul (hz n ht) (hv n ht) hV (mul_nonneg hK₁ hlog)
      have hh := (hR n ht _).trans (mul_le_mul_of_nonneg_left
        (henergy.trans hprod) (div_nonneg hM (sq_nonneg _)))
      convert hh using 1 <;> dsimp [w] <;> ring
    · simp only [u, if_neg ht]
      exact mul_nonneg hcoeff (by dsimp [w]; positivity)
  have hw := square_series_bound L H D hL hH hD
  have hs := Summable.of_nonneg_of_le hun hb (hw.1.mul_left (M*K₁*K₂))
  refine ⟨hs, (hs.tsum_le_tsum hb (hw.1.mul_left (M*K₁*K₂))).trans ?_⟩
  rw [tsum_mul_left]
  have hh := mul_le_mul_of_nonneg_left hw.2 hcoeff
  convert hh using 1 <;> ring

end GramCov
