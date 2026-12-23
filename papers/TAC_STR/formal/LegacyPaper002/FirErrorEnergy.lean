import LegacyPaper002.ActualFirRecursion

set_option autoImplicit false
open Matrix Polynomial Set
namespace Paper002.Moment

theorem fir_known_error_energy {d : ℕ} (I₀ : Mat d) (hI₀ : I₀.PosDef)
    (H : ℕ → Mat d) (hH : ∀ j, (H j).PosSemidef)
    (L Dt κ C a : ℝ) (hDt : 0 < Dt) (hDtL : Dt ≤ L)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1) (ha : 0 < a) (ha2 : a < 1/2)
    (hlower : ∀ x : Vec d, L*coordinateSquare x ≤ x ⬝ᵥ(I₀*ᵥx))
    (htrace : ∀ j, Matrix.trace (H j) ≤ Dt) :
    let lev := fun j => Matrix.trace ((informationPrefix I₀ H j)⁻¹*H j)
    Summable (fun n => (knownError κ C (1-a) lev n)^2) ∧
      (∑' n, (knownError κ C (1-a) lev n)^2) ≤
        C^2/(1-κ)+C^2/(1-κ)^2*((2*Dt^(1-2*a)/(1-2*a))*d*L^(-(1-2*a))) := by
  intro lev
  have hs := fir_leverage_real_sum I₀ hI₀ H hH L Dt (2*(1-a)) hDt hDtL (by linarith) (by linarith) hlower htrace
  have hn (j : ℕ) : 0 ≤ lev j := trace_inverse_psd_nonnegative _ _
    (information_prefix_positive I₀ hI₀ H hH j) (hH j)
  obtain ⟨hζ,henergy⟩ := known_error_energy κ C (1-a) lev hκ hκ1 hn hs.1
  refine ⟨hζ,henergy.trans ?_⟩
  have hi := inverse_spectral_trace_bound I₀ hI₀ L (2*(1-a)-1) (hDt.trans_le hDtL) (by linarith) hlower
  have hc : 0 ≤ 2*Dt^(2*(1-a)-1)/(2*(1-a)-1) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hDt.le _)) (by linarith)
  have hb := hs.2.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hi hc)
  have he : 2*(1-a)-1=1-2*a := by ring
  rw [he] at hb
  have hcoef : 0 ≤ C^2/(1-κ)^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  simpa only [mul_assoc] using add_le_add_left (mul_le_mul_of_nonneg_left hb hcoef) (C^2/(1-κ))

end Paper002.Moment
