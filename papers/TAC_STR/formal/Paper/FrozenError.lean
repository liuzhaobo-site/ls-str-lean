import Paper.ClosedLoop
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false
namespace GramCov
open Matrix RLS

theorem frozen_predictor_identity {d : ℕ} (Γ : Mat d) (φ θhat truth e f : Vec d)
    (reference : ℝ) (hθ : θhat = truth + Γ *ᵥ e) (hce : φ ⬝ᵥ θhat = reference) :
    φ ⬝ᵥ (truth + Γ *ᵥ f) = reference + (Γᵀ *ᵥ φ) ⬝ᵥ (f-e) := by
  have hp (x : Vec d) : φ ⬝ᵥ (Γ *ᵥ x) = (Γᵀ *ᵥ φ) ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hθ, dotProduct_add, hp e] at hce
  rw [dotProduct_add, hp f, dotProduct_sub]
  linarith

theorem closed_frozen_predictor {p q : ℕ} (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) (n : ℕ) (Γ : Mat (p+(q+1))) (e f : Vec (p+(q+1)))
    (hθ : (closedRun p q truth s₀ r w n).1.1 = truth + Γ *ᵥ e)
    (hgain : closedGain p q (closedRun p q truth s₀ r w n) ≠ 0) :
    closedTrajectory p q truth s₀ r w n ⬝ᵥ (truth + Γ *ᵥ f) =
      r n + (Γᵀ *ᵥ closedTrajectory p q truth s₀ r w n) ⬝ᵥ (f-e) := by
  exact frozen_predictor_identity Γ _ _ truth e f (r n) hθ
    (closed_ce p q _ (r n) hgain)

theorem frozen_window_residual {d : ℕ} (e : ℕ → Vec d) (φ : Vec d)
    (a j : ℕ) (h : a ≤ j) :
    (e a - e j) ⬝ᵥ φ = -∑ t ∈ Finset.Ico a j, (e (t+1)-e t) ⬝ᵥ φ := by
  have hs : (∑ t ∈ Finset.Ico a j, (e (t+1)-e t)) = e j-e a := by
    induction j, h using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [Finset.sum_Ico_succ_top hj, ih]
      abel
  rw [← sum_dotProduct, hs, sub_dotProduct, sub_dotProduct]
  ring

theorem frozen_window_energy_bound {d : ℕ} (e : ℕ → Vec d) (φ : Vec d)
    (a j : ℕ) (h : a ≤ j) :
    ((e a-e j) ⬝ᵥ φ)^2 ≤ ((j-a : ℕ) : ℝ) *
      (∑ t ∈ Finset.Ico a j, ∑ r, (e (t+1) r-e t r)^2) * ∑ r, φ r^2 := by
  classical
  rw [frozen_window_residual e φ a j h, neg_sq]
  have hfirst := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico a j)
    (fun t => (e (t+1)-e t) ⬝ᵥ φ) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.card_Ico] at hfirst
  have hsecond : (∑ t ∈ Finset.Ico a j, ((e (t+1)-e t) ⬝ᵥ φ)^2) ≤
      (∑ t ∈ Finset.Ico a j, ∑ r, (e (t+1) r-e t r)^2) * ∑ r, φ r^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro t _
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => e (t+1) r-e t r) φ
  have hh := mul_le_mul_of_nonneg_left hsecond (Nat.cast_nonneg (j-a) : (0 : ℝ) ≤ (j-a : ℕ))
  calc
    _ ≤ ((j-a : ℕ) : ℝ) * ∑ t ∈ Finset.Ico a j, ((e (t+1)-e t) ⬝ᵥ φ)^2 := by
      simpa only [mul_comm] using hfirst
    _ ≤ _ := by simpa only [mul_assoc] using hh

end GramCov
