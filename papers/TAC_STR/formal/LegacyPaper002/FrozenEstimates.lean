import LegacyPaper002.FrozenDerivativeBounds

set_option autoImplicit false
open Matrix Polynomial
namespace Paper002.Moment

theorem fir_uniform_frozen_estimates {q : ℕ} (b : Vec q)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn q b).map Complex.ofRealHom).eval z ≠ 0) :
    ∃ δ C σ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < σ ∧ σ < 1 ∧
      ∀ ρ : ℝ, σ^2 < ρ → ρ < 1 → ∀ θ : Vec q,
      ‖WithLp.toLp 2 (θ-b)‖ ≤ δ →
      (parameterPolynomial (WithLp.toLp 2 θ)).coeff 0 ≠ 0 ∧
      (∀ k : ℕ,
        (|PowerSeries.coeff k ((Polynomial.ofFn q b : PowerSeries ℝ)*(Polynomial.ofFn q θ : PowerSeries ℝ)⁻¹)|+
          |PowerSeries.coeff k ((Polynomial.ofFn q b : PowerSeries ℝ)*((Polynomial.ofFn q θ : PowerSeries ℝ)⁻¹)^2)| ≤ C*σ^k) ∧
        (|PowerSeries.coeff k ((Polynomial.ofFn q b : PowerSeries ℝ)*(Polynomial.ofFn q θ : PowerSeries ℝ)⁻¹)-(if k=0 then 1 else 0)| ≤
          C*‖WithLp.toLp 2 (θ-b)‖*σ^k)) ∧
      ∀ r : ℕ → ℝ,
      (∀ (n : ℕ) (x : Vec q),
        (x ⬝ᵥ(Matrix.vecMulVec (firKnownRegressor (Polynomial.ofFn q θ) r q n)
            (firKnownRegressor (Polynomial.ofFn q θ) r q n)*ᵥx) ≤
          (C^2/(1-σ^2/ρ))*(x ⬝ᵥ(firProfile ρ (firKnownRegressor (Polynomial.ofFn q b) r q) n*ᵥx))) ∧
        (x ⬝ᵥ(Matrix.vecMulVec (firKnownRegressor (Polynomial.ofFn q θ) r q n-firKnownRegressor (Polynomial.ofFn q b) r q n)
            (firKnownRegressor (Polynomial.ofFn q θ) r q n-firKnownRegressor (Polynomial.ofFn q b) r q n)*ᵥx) ≤
          (C^2/(1-σ^2/ρ))*‖WithLp.toLp 2 (θ-b)‖^2*
            (x ⬝ᵥ(firProfile ρ (firKnownRegressor (Polynomial.ofFn q b) r q) n*ᵥx)))) ∧
      (∀ (j : ℕ) (m : ℤ), m ≤ j → (j:ℤ)-(q:ℤ)+1 ≤ m →
        ∀ a : EuclideanSpace ℝ (Fin q),
        (fderiv ℝ (frozenScalarTime r m) (WithLp.toLp 2 θ) a)^2 ≤
          (C^2/(1-σ^2/ρ))*(ρ⁻¹)^(q-1)*
            (WithLp.ofLp a ⬝ᵥ(firProfile ρ (firKnownRegressor (Polynomial.ofFn q b) r q) j*ᵥWithLp.ofLp a))) := by
  obtain ⟨δ₁,C,σ,hd₁,hC,hσ,hσ1,hcoeff⟩ := fir_uniform_analytic_coefficients b hB
  obtain ⟨δ₂,U,τ,hd₂,hU,hτ,hτ1,hu⟩ := fir_uniform_inverse_exponential b hB
  have hconst : PowerSeries.constantCoeff (Polynomial.ofFn q b : PowerSeries ℝ) ≠ 0 := by
    have hz := hB 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero] using hz
  refine ⟨min δ₁ δ₂,C,σ,lt_min hd₁ hd₂,hC,hσ,hσ1,?_⟩
  intro ρ hσρ hρ1 θ hθ
  have hc := hcoeff θ (hθ.trans (min_le_left _ _))
  have hθ0 : (parameterPolynomial (WithLp.toLp 2 θ)).coeff 0 ≠ 0 := by
    simpa only [parameterPolynomial,WithLp.ofLp_toLp,Polynomial.constantCoeff_coe] using
      (hu θ (hθ.trans (min_le_right _ _))).1
  refine ⟨hθ0,hc,?_⟩
  intro r
  have hρ : 0 < ρ := (sq_nonneg σ).trans_lt hσρ
  constructor
  · intro n x
    constructor
    · rw [frozen_regressor_convolution _ _ r hconst q n]
      exact causal_vector_matrix_bound _ _ C σ ρ hC hσ.le hρ hσρ
        (fun k => (le_add_of_nonneg_right (abs_nonneg _)).trans (hc k).1) n x
    · rw [frozen_difference_convolution _ _ r hconst q n]
      have h := causal_vector_matrix_bound
        (fun k => PowerSeries.coeff k ((Polynomial.ofFn q b : PowerSeries ℝ)*(Polynomial.ofFn q θ : PowerSeries ℝ)⁻¹)-(if k=0 then 1 else 0))
        (firKnownRegressor (Polynomial.ofFn q b) r q) (C*‖WithLp.toLp 2 (θ-b)‖) σ ρ
        (mul_nonneg hC (norm_nonneg _)) hσ.le hρ hσρ (fun k => (hc k).2) n x
      convert h using 1 <;> ring
  · intro j m hmj hjm a
    apply frozen_derivative_matrix_bound _ hconst _ hθ0 r C σ ρ hC hσ.le hρ hρ1.le hσρ _ j m hmj hjm a
    intro k
    simpa only [parameterPolynomial,WithLp.ofLp_toLp] using
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hc k).1

end Paper002.Moment
