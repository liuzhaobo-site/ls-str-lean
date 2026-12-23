import LegacyPaper002.FirErrorRecursion
import LegacyPaper002.FirComparison

set_option autoImplicit false
open Matrix Polynomial Set
namespace Paper002.Moment

theorem fir_actual_information_step (q : ℕ) (truth : Vec (0+(q+1)))
    (s : ClosedState 0 q) (r w : ℝ) :
    firActualInformation q (closedStep 0 q truth s r w)=
      informationNext (firActualInformation q s) (firActualRegressor q s r) := rfl

theorem fir_actual_information_run (q : ℕ) (truth : Vec (0+(q+1)))
    (s₀ : ClosedState 0 q) (r w : ℕ → ℝ) (n : ℕ) :
    firActualInformation q (closedRun 0 q truth s₀ r w n)=
      information (firActualInformation q s₀) (fun j => firActualRegressor q (closedRun 0 q truth s₀ r w j) (r j)) n := by
  induction n with
  | zero => simp only [closedRun,information,Finset.sum_range_zero,add_zero]
  | succ n ih =>
    change firActualInformation q (closedStep 0 q truth _ _ _)=_
    rw [fir_actual_information_step,information_successor,ih]

theorem fir_gamma_nonnegative {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (D : FirFilterData b hB) (δ ρ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ D.radius)
    (hρ : D.decay^2 < ρ) (hρ1 : ρ < 1) (r : ℕ → ℝ) (j : ℕ) (K : Vec (q+1)) :
    0 ≤ frozenGain b δ r j (WithLp.toLp 2 K) := by
  have hbdd : BddAbove (frozenGainSet b δ r j (WithLp.toLp 2 K)) := by
    apply frozen_gain_bounded b δ r j _
      ((D.coefficientC^2/(1-D.decay^2/ρ))*(ρ⁻¹)^q*
        (K ⬝ᵥ(firProfile ρ (firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1)) j*ᵥK)))
    intro θ hθ m hmj hjm
    have hθ' : ‖WithLp.toLp 2 (WithLp.ofLp θ-b)‖ ≤ D.radius := by
      simpa only [WithLp.toLp_sub,WithLp.toLp_ofLp] using hθ.trans hδ
    simpa only [WithLp.toLp_ofLp,WithLp.ofLp_toLp,Nat.add_sub_cancel] using
      (D.frozen ρ hρ hρ1 (WithLp.ofLp θ) hθ' r).2 j m hjm hmj (WithLp.toLp 2 K)
  exact frozen_gain_nonnegative b b δ (by simpa only [sub_self,WithLp.toLp_zero,norm_zero] using hδ0) r j K hbdd

theorem actual_fir_error_recursion {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (D : FirFilterData b hB) (δ ρ c L R Dt a : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ D.radius)
    (hρ : D.decay^2 < ρ) (hρ1 : ρ < 1) (hc : 0 < c) (hL : 0 < L)
    (hR : 0 ≤ R) (hDt : 0 ≤ Dt) (hDtL : Dt ≤ L) (ha : 0 < a) (ha2 : a < 1/2)
    (truth : Vec (0+(q+1))) (s : ClosedState 0 q) (r : ℕ → ℝ) (w : ℝ) (j : ℕ)
    (A : Mat (q+1)) (hA : A.PosDef) (hS : s.1.2.PosDef)
    (hlower : ∀ x : Vec (q+1), L*coordinateSquare x ≤ x ⬝ᵥ(A*ᵥx))
    (hcomp : ∀ x : Vec (q+1), c*(x ⬝ᵥ(A*ᵥx)) ≤ x ⬝ᵥ(firActualInformation q s*ᵥx))
    (hθ : ‖WithLp.toLp 2 (firActualParameter q s-b)‖ ≤ δ)
    (hnew : ‖WithLp.toLp 2 (firActualParameter q (closedStep 0 q truth s (r j) w)-b)‖ ≤ δ)
    (herr : |closedPhi 0 q s (r j) ⬝ᵥtruth-r j| ≤ R)
    (hlevD : Matrix.trace (A⁻¹*firProfile ρ (firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1)) j) ≤ Dt/L)
    (hw : 0 < Matrix.trace (A⁻¹*firProfile ρ (firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1)) j) →
      |w| ≤ (Matrix.trace (A⁻¹*firProfile ρ (firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1)) j))^(-a)) :
    let H := firProfile ρ (firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1)) j
    let lev := Matrix.trace (A⁻¹*H)
    let W := D.coefficientC^2/(1-D.decay^2/ρ)
    let G := W*(ρ⁻¹)^q
    let B := (Real.sqrt (2*G*W)+Real.sqrt (2*G))/c
    let C := D.normC*(q+1)*B*(1+R)
    let e := companionNorm b hB (firActualRegressor q s (r j)-
      firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q s)) r (q+1) j)
    companionNorm b hB (firActualRegressor q (closedStep 0 q truth s (r j) w) (r (j+1))-
      firKnownRegressor (Polynomial.ofFn (q+1) (firActualParameter q (closedStep 0 q truth s (r j) w))) r (q+1) (j+1)) ≤
      (D.contraction+C*Dt^(1/2-a)*L^(a-1))*e+C*lev^(1-a) := by
  intro H lev W G B C e
  have hρ0 : 0 < ρ := (sq_nonneg D.decay).trans_lt hρ
  have hlev : 0 ≤ lev := trace_inverse_psd_nonnegative A H hA (fir_profile_positive ρ _ hρ0.le j)
  have he : 0 ≤ e := apply_nonneg (companionNorm b hB) _
  have hB0 : 0 ≤ B := div_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hc.le
  have hA0 : 0 ≤ D.normC*(q+1) := mul_nonneg (by linarith [D.normC_gt_one]) (by positivity)
  have hgain := actual_fir_double_leverage b hB D δ ρ c L hδ0 hδ hρ hρ1 hc hL s hθ r j A hA hS hlower hcomp
  have hg : frozenGain b δ r j (WithLp.toLp 2 (firActualGain q s (r j))) ≤ B*(lev+Real.sqrt (lev/L)*e) :=
    hgain.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left (D.norm_lower _) (Real.sqrt_nonneg _)) _) hB0)
  have hrec := leverage_error_recursion _ e D.contraction (D.normC*(q+1)) B R Dt L a lev
    (frozenGain b δ r j (WithLp.toLp 2 (firActualGain q s (r j)))) w
    (closedPhi 0 q s (r j) ⬝ᵥtruth-r j) he hA0 hB0 hR hDt hL hDtL ha ha2 hlev hlevD
    (fir_gamma_nonnegative b hB D δ ρ hδ0 hδ hρ hρ1 r j _) hg hw herr
    (D.exchange δ hδ truth s r w j hS hθ hnew)
  rw [recursion_coefficient_identity Dt L a hDt hL] at hrec
  simpa only [C,mul_assoc] using hrec

end Paper002.Moment
