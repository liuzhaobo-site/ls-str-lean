import LegacyPaper002.FirComparison
import LegacyPaper002.FirErrorEnergy

set_option autoImplicit false
open Matrix Polynomial Set
namespace Paper002.Moment

theorem fir_comparison_from_errors {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (D : FirFilterData b hB) (δ ρ c L E : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ D.radius)
    (hρ : D.decay^2 < ρ) (hρ1 : ρ < 1) (hc : 0 ≤ c) (hc1 : c ≤ 1/4)
    (hcr : c ≤ (1-ρ)/32) (hL : 0 ≤ L) (hE : E ≤ L/4)
    (hsmall : (D.coefficientC^2/(1-D.decay^2/ρ))*δ^2/(1-ρ) ≤ 1/4)
    (I₀ : Mat (q+1)) (hlower : ∀ x : Vec (q+1), L*coordinateSquare x ≤ x ⬝ᵥ(I₀*ᵥx))
    (r : ℕ → ℝ) (θ φ : ℕ → Vec (q+1)) (ζ : ℕ → ℝ)
    (hζ : Summable (fun j => (ζ j)^2)) (henergy : (∑' j, (ζ j)^2) ≤ E)
    (n : ℕ) (hθ : ∀ j < n, ‖WithLp.toLp 2 (θ j-b)‖ ≤ δ)
    (he : ∀ j < n, ‖WithLp.toLp 2 (φ j-firKnownRegressor (Polynomial.ofFn (q+1) (θ j)) r (q+1) j)‖ ≤ ζ j) :
    let H := firProfile ρ (firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1))
    (∀ x : Vec (q+1), 2*c*(x ⬝ᵥ(informationPrefix I₀ (knownMajorant H ζ) n*ᵥx)) ≤ x ⬝ᵥ(information I₀ φ n*ᵥx)) ∧
    (∀ j < n, ∀ x : Vec (q+1), x ⬝ᵥ(Matrix.vecMulVec (φ j) (φ j)*ᵥx) ≤
      (2*(D.coefficientC^2/(1-D.decay^2/ρ)+1))*(x ⬝ᵥ(knownMajorant H ζ j*ᵥx))) := by
  intro H
  let W := D.coefficientC^2/(1-D.decay^2/ρ)
  let ψ := firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1)
  let f := fun j => firKnownRegressor (Polynomial.ofFn (q+1) (θ j)) r (q+1) j
  have hρ0 : 0 ≤ ρ := (sq_nonneg D.decay).trans hρ.le
  have hρp : 0 < ρ := (sq_nonneg D.decay).trans_lt hρ
  have hW : 0 ≤ W := div_nonneg (sq_nonneg _) (sub_nonneg.mpr ((div_le_one hρp).mpr hρ.le))
  have hf (j : ℕ) (hj : j < n) := (D.frozen ρ hρ hρ1 (θ j) ((hθ j hj).trans hδ) r).1 j
  have hclose (j : ℕ) (hj : j < n) (x : Vec (q+1)) :
      (x ⬝ᵥ(f j-ψ j))^2 ≤ W*δ^2*(x ⬝ᵥ(H j*ᵥx)) := by
    have hh := ((hf j hj) x).2
    rw [outer_quadratic] at hh
    have hdist := pow_le_pow_left₀ (norm_nonneg _) (hθ j hj) 2
    have hp : 0 ≤ x ⬝ᵥ(H j*ᵥx) := by simpa only [star_trivial] using (fir_profile_positive ρ ψ hρ0 j).2 x
    have hm := mul_le_mul_of_nonneg_right hdist (mul_nonneg hW hp)
    exact hh.trans (by nlinarith)
  have hgram := frozen_gram_lower ρ W δ hρ0 hρ1 hW hsmall ψ f n hclose
  constructor
  · apply improved_information_comparison I₀ _ _ (regressorGram ψ n) c ρ E L hc hc1 hρ1 hcr hE hL
    · simpa only [regressorGram,one_smul] using weighted_matrix_positive (Finset.range n) (fun _ => (1:ℝ))
        (fun j => Matrix.vecMulVec (ψ j) (ψ j)) (fun _ _ => zero_le_one) (fun j _ => outer_positive (ψ j))
    · exact hlower
    · exact actual_information_lower I₀ ψ f φ ζ n E hζ henergy hgram he
    · exact known_majorant_prefix_upper I₀ ρ ψ ζ hρ0 hρ1 hζ E henergy n
  · intro j hj x
    have h := perturbed_outer_majorant (H j) (fir_profile_positive ρ ψ hρ0 j) (f j) (φ j-f j) W (ζ j) hW
      (he j hj) (fun v => ((hf j hj) v).1) x
    simpa only [add_sub_cancel] using h

end Paper002.Moment
