import LegacyPaper002.FirDoubleLeverage

set_option autoImplicit false
open Matrix Polynomial Set
namespace Paper002.Moment

theorem double_leverage_linearization (g c G W lev L E : ℝ)
    (hc : 0 < c) (hG : 0 ≤ G) (hW : 0 ≤ W) (hlev : 0 ≤ lev)
    (hL : 0 < L) (hE : 0 ≤ E)
    (hb : c^2*g^2 ≤ G*lev*(2*W*lev+2*E^2/L)) :
    g ≤ (Real.sqrt (2*G*W)+Real.sqrt (2*G))/c*(lev+Real.sqrt (lev/L)*E) := by
  let a := Real.sqrt (2*G*W)*lev
  let b := Real.sqrt (2*G)*Real.sqrt (lev/L)*E
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) hlev
  have hbn : 0 ≤ b := by dsimp [b];positivity
  have hasq : a^2=2*G*W*lev^2 := by
    dsimp [a]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hbsq : b^2=2*G*(lev/L)*E^2 := by
    dsimp [b]
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (div_nonneg hlev hL.le)]
  have hcg : c*g ≤ a+b := by
    apply le_of_sq_le_sq _ (add_nonneg ha hbn)
    have hab : 0 ≤ a*b := mul_nonneg ha hbn
    simp only [div_eq_mul_inv] at hb hbsq
    nlinarith
  have hsmall : g ≤ (a+b)/c := (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hcg)
  apply hsmall.trans
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right hc).mpr
  dsimp [a,b]
  have hp : 0 ≤ Real.sqrt (2*G)*lev := mul_nonneg (Real.sqrt_nonneg _) hlev
  have hq : 0 ≤ Real.sqrt (2*G*W)*Real.sqrt (lev/L)*E := by positivity
  nlinarith

theorem fir_double_leverage_linear {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (D : FirFilterData b hB) (δ ρ c L : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ D.radius)
    (hρ : D.decay^2 < ρ) (hρ1 : ρ < 1) (hc : 0 < c) (hL : 0 < L)
    (θ φ : Vec (q+1)) (hθ : ‖WithLp.toLp 2 (θ-b)‖ ≤ δ)
    (r : ℕ → ℝ) (j : ℕ) (A S : Mat (q+1)) (hA : A.PosDef) (hS : S.PosDef)
    (hlower : ∀ x : Vec (q+1), L*coordinateSquare x ≤ x ⬝ᵥ(A*ᵥx))
    (hcomp : ∀ x : Vec (q+1), c*(x ⬝ᵥ(A*ᵥx)) ≤ x ⬝ᵥ(S*ᵥx)) :
    let H := firProfile ρ (firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1)) j
    let lev := Matrix.trace (A⁻¹*H)
    let W := D.coefficientC^2/(1-D.decay^2/ρ)
    let G := W*(ρ⁻¹)^q
    let K := (informationNext S φ)⁻¹*ᵥφ
    frozenGain b δ r j (WithLp.toLp 2 K) ≤
      (Real.sqrt (2*G*W)+Real.sqrt (2*G))/c*
        (lev+Real.sqrt (lev/L)*‖WithLp.toLp 2 (φ-firKnownRegressor (Polynomial.ofFn (q+1) θ) r (q+1) j)‖) := by
  intro H lev W G K
  have hρ0 : 0 < ρ := (sq_nonneg D.decay).trans_lt hρ
  have hW : 0 ≤ W := div_nonneg (sq_nonneg _) (sub_nonneg.mpr ((div_le_one hρ0).mpr hρ.le))
  have hG : 0 ≤ G := mul_nonneg hW (pow_nonneg (inv_nonneg.mpr hρ0.le) _)
  have hlev : 0 ≤ lev := trace_inverse_psd_nonnegative A H hA (fir_profile_positive ρ _ hρ0.le j)
  apply double_leverage_linearization _ c G W lev L _ hc hG hW hlev hL (norm_nonneg _)
  have hb := fir_double_leverage_squared b hB D δ ρ c L hδ0 hδ hρ hρ1 hc hL θ φ hθ r j A S hA hS hlower hcomp
  simpa only [coordinate_square_euclidean] using hb

end Paper002.Moment
