import LegacyPaper002.FirComparisonFromErrors
import LegacyPaper002.NoiseStopProbability

set_option autoImplicit false
open Matrix Polynomial Set
namespace Paper002.Moment

theorem fir_stopped_comparison_of_bounds {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (D : FirFilterData b hB) (δ ρ c L Dt a κ C R E : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ D.radius) (hρ : D.decay^2 < ρ) (hρ1 : ρ < 1)
    (hc : 0 < c) (hc1 : c ≤ 1/4) (hcr : c ≤ (1-ρ)/32)
    (hL : 0 < L) (hDt : 0 < Dt) (hDtL : Dt ≤ L) (ha : 0 < a) (ha2 : a < 1/2)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1) (hC : 0 ≤ C) (hR : 0 ≤ R) (hE : E ≤ L/4)
    (s₀ : ClosedState 0 q) (hI₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ) (T : WithTop ℕ)
    (hlower : ∀ x : Vec (q+1), L*coordinateSquare x ≤ x ⬝ᵥ(firActualInformation q s₀*ᵥx)) :
    let truth := Fin.append (fun i : Fin 0 => Fin.elim0 i) b
    let run := closedRun 0 q truth s₀ r w
    let θ := fun j => firActualParameter q (run j)
    let φ := fun j => firActualRegressor q (run j) (r j)
    let H := firProfile ρ (firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1))
    let lev := fun j => Matrix.trace ((informationPrefix (firActualInformation q s₀) H j)⁻¹*H j)
    let W := D.coefficientC^2/(1-D.decay^2/ρ)
    let G := W*(ρ⁻¹)^q
    let B := (Real.sqrt (2*G*W)+Real.sqrt (2*G))/c
    let C₀ := D.normC*(q+1)*B*(1+R)
    let f := fun j => firKnownRegressor (Polynomial.ofFn (q+1) (θ j)) r (q+1) j
    let ζ := knownError κ C (1-a) lev
    (∀ j : ℕ, (j:WithTop ℕ) < T → ‖WithLp.toLp 2 (θ j-b)‖ ≤ δ) →
    (∀ j : ℕ, (j:WithTop ℕ) < T → |closedPhi 0 q (run j) (r j) ⬝ᵥtruth-r j| ≤ R) →
    (∀ j : ℕ, (j+1:ℕ) < T → 0 < lev j → |w j| ≤ (lev j)^(-a)) →
    (∀ j : ℕ, Matrix.trace (H j) ≤ Dt) →
    companionNorm b hB (φ 0-f 0) ≤ C → C₀ ≤ C →
    D.contraction+C₀*Dt^(1/2-a)*L^(a-1) ≤ κ →
    W*δ^2/(1-ρ) ≤ 1/4 →
    (∑' j, (ζ j)^2) ≤ E →
    (∀ n : ℕ, (n:WithTop ℕ) < T → companionNorm b hB (φ n-f n) ≤ ζ n) ∧
    (∀ n : ℕ, (n:WithTop ℕ) ≤ T → ∀ x : Vec (q+1),
      2*c*(x ⬝ᵥ(informationPrefix (firActualInformation q s₀) (knownMajorant H ζ) n*ᵥx)) ≤
        x ⬝ᵥ(firActualInformation q (run n)*ᵥx)) ∧
    (∀ n : ℕ, (n:WithTop ℕ) < T → ∀ x : Vec (q+1),
      x ⬝ᵥ(Matrix.vecMulVec (φ n) (φ n)*ᵥx) ≤ (2*(W+1))*(x ⬝ᵥ(knownMajorant H ζ n*ᵥx))) := by
  intro truth run θ φ H lev W G B C₀ f ζ hθ hRbound hw htrace hinit hC₀ hκbound hsmall henergy
  let I₀ := firActualInformation q s₀
  have hI : I₀.PosDef := fir_actual_information_positive q s₀ hI₀
  have hρ0 : 0 ≤ ρ := (sq_nonneg D.decay).trans hρ.le
  have hH (n : ℕ) : (H n).PosSemidef := fir_profile_positive ρ _ hρ0 n
  have hA (n : ℕ) : (informationPrefix I₀ H n).PosDef := information_prefix_positive I₀ hI H hH n
  have hlow (n : ℕ) (x : Vec (q+1)) : L*coordinateSquare x ≤ x ⬝ᵥ(informationPrefix I₀ H n*ᵥx) := by
    rw [information_prefix_quadratic]
    exact (hlower x).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg (fun j _ => by simpa only [star_trivial] using (hH j).2 x)))
  have hlev (n : ℕ) : 0 ≤ lev n := trace_inverse_psd_nonnegative _ _ (hA n) (hH n)
  have hlevDt (n : ℕ) : lev n ≤ Dt/L :=
    (trace_inverse_bound _ _ (hA n) (hH n) L hL (hlow n)).trans (div_le_div_of_nonneg_right (htrace n) hL.le)
  have hζ := (fir_known_error_energy I₀ hI H hH L Dt κ C a hDt hDtL hκ hκ1 ha ha2 hlower htrace).1
  have hB0 : 0 ≤ B := div_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hc.le
  have hnormC : 0 ≤ D.normC := by linarith [D.normC_gt_one]
  have hC₀0 : 0 ≤ C₀ := by dsimp [C₀];positivity
  have hζ0 (n : ℕ) : 0 ≤ ζ n := known_error_nonnegative κ C (1-a) lev hκ hC hlev n
  have hIactual (n : ℕ) : firActualInformation q (run n)=information I₀ φ n := fir_actual_information_run q truth s₀ r w n
  have hall (n : ℕ) :
      ((n:WithTop ℕ) < T → companionNorm b hB (φ n-f n) ≤ ζ n) ∧
      ((n:WithTop ℕ) ≤ T → ∀ x : Vec (q+1),
        2*c*(x ⬝ᵥ(informationPrefix I₀ (knownMajorant H ζ) n*ᵥx)) ≤ x ⬝ᵥ(firActualInformation q (run n)*ᵥx)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have herr : (n:WithTop ℕ) < T → companionNorm b hB (φ n-f n) ≤ ζ n := by
        intro hn
        cases n with
        | zero => exact hinit
        | succ k =>
          have hk : (k:WithTop ℕ) < T := lt_trans (by exact_mod_cast Nat.lt_succ_self k) hn
          have hek := (ih k (Nat.lt_succ_self k)).1 hk
          have hcomp (x : Vec (q+1)) : c*(x ⬝ᵥ(informationPrefix I₀ H k*ᵥx)) ≤ x ⬝ᵥ(firActualInformation q (run k)*ᵥx) := by
            have hp := (ih k (Nat.lt_succ_self k)).2 hk.le x
            have hprefix : x ⬝ᵥ(informationPrefix I₀ H k*ᵥx) ≤ x ⬝ᵥ(informationPrefix I₀ (knownMajorant H ζ) k*ᵥx) := by
              rw [information_prefix_quadratic,information_prefix_quadratic]
              apply add_le_add_left
              apply Finset.sum_le_sum
              intro j hj
              simp only [knownMajorant,Matrix.add_mulVec,dotProduct_add,scalar_identity_quadratic]
              exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ => sq_nonneg _)))
            have hnon : 0 ≤ x ⬝ᵥ(informationPrefix I₀ (knownMajorant H ζ) k*ᵥx) := by
              simpa only [star_trivial] using (information_prefix_positive I₀ hI _ (known_majorant_positive H ζ hH) k).posSemidef.2 x
            nlinarith [mul_le_mul_of_nonneg_left hprefix hc.le]
          have hr := actual_fir_error_recursion b hB D δ ρ c L R Dt a hδ0 hδ hρ hρ1 hc hL hR hDt.le hDtL ha ha2
            truth (run k) r (w k) k (informationPrefix I₀ H k) (hA k)
            (closed_information_positive 0 q truth s₀ hI₀ r w k) (hlow k) hcomp (hθ k hk)
            (hθ (k+1) hn) (hRbound k hk) (hlevDt k) (hw k hn)
          have he0 : 0 ≤ companionNorm b hB (φ k-f k) := apply_nonneg _ _
          have hpow : 0 ≤ (lev k)^(1-a) := Real.rpow_nonneg (hlev k) _
          have heq : run (k+1)=closedStep 0 q truth (run k) (r k) (w k) := rfl
          change companionNorm b hB (φ (k+1)-f (k+1)) ≤ κ*ζ k+C*(lev k)^(1-a)
          have hrec : companionNorm b hB (φ (k+1)-f (k+1)) ≤
              (D.contraction+C₀*Dt^(1/2-a)*L^(a-1))*companionNorm b hB (φ k-f k)+C₀*(lev k)^(1-a) := hr
          have h1 := mul_le_mul_of_nonneg_right hκbound he0
          have h2 := mul_le_mul_of_nonneg_left hek hκ
          have h3 := mul_le_mul_of_nonneg_right hC₀ hpow
          nlinarith
      refine ⟨herr,?_⟩
      intro hn x
      have he (j : ℕ) (hj : j < n) : ‖WithLp.toLp 2 (φ j-f j)‖ ≤ ζ j :=
        (D.norm_lower _).trans ((ih j hj).1 (lt_of_lt_of_le (by exact_mod_cast hj) hn))
      have hresult := fir_comparison_from_errors b hB D δ ρ c L E hδ0 hδ hρ hρ1 hc.le hc1 hcr hL.le hE hsmall
        I₀ hlower r θ φ ζ hζ henergy n (fun j hj => hθ j (lt_of_lt_of_le (by exact_mod_cast hj) hn)) he
      rw [hIactual]
      exact hresult.1 x
  refine ⟨fun n hn => (hall n).1 hn,fun n hn => (hall n).2 hn,?_⟩
  intro n hn x
  have he (j : ℕ) (hj : j < n+1) : ‖WithLp.toLp 2 (φ j-f j)‖ ≤ ζ j :=
    (D.norm_lower _).trans ((hall j).1 (lt_of_le_of_lt (by exact_mod_cast Nat.le_of_lt_succ hj) hn))
  have hresult := fir_comparison_from_errors b hB D δ ρ c L E hδ0 hδ hρ hρ1 hc.le hc1 hcr hL.le hE hsmall
    I₀ hlower r θ φ ζ hζ henergy (n+1)
    (fun j hj => hθ j (lt_of_le_of_lt (by exact_mod_cast Nat.le_of_lt_succ hj) hn)) he
  exact hresult.2 n (Nat.lt_succ_self n) x

end Paper002.Moment
