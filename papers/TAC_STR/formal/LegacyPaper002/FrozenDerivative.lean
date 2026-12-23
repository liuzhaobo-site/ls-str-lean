import LegacyPaper002.FrozenResponse
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option autoImplicit false
open Matrix Polynomial
namespace Paper002.Moment

noncomputable def parameterPolynomial {q : ℕ} (θ : EuclideanSpace ℝ (Fin q)) : Polynomial ℝ :=
  Polynomial.ofFn q (WithLp.ofLp θ)

noncomputable def coefficientProjection (q n : ℕ) : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ :=
  if h : n < q then PiLp.proj 2 (fun _ : Fin q => ℝ) ⟨n,h⟩ else 0

theorem parameter_coefficient {q : ℕ} (n : ℕ) (θ : EuclideanSpace ℝ (Fin q)) :
    (parameterPolynomial θ).coeff n=coefficientProjection q n θ := by
  by_cases h : n < q
  · simp [parameterPolynomial,coefficientProjection,h,Polynomial.ofFn_coeff_eq_val_of_lt _ h]
  · simp [parameterPolynomial,coefficientProjection,h,Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt h)]

theorem inverse_coefficient_differentiable {q : ℕ} (θ : EuclideanSpace ℝ (Fin q))
    (hθ : (parameterPolynomial θ).coeff 0 ≠ 0) (n : ℕ) :
    DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin q) =>
      PowerSeries.coeff n (parameterPolynomial v : PowerSeries ℝ)⁻¹) θ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he : (fun v : EuclideanSpace ℝ (Fin q) => PowerSeries.coeff n (parameterPolynomial v : PowerSeries ℝ)⁻¹)=
        (fun v : EuclideanSpace ℝ (Fin q) => if n=0 then (PowerSeries.constantCoeff (parameterPolynomial v : PowerSeries ℝ))⁻¹
          else -(PowerSeries.constantCoeff (parameterPolynomial v : PowerSeries ℝ))⁻¹ *
            ∑ i ∈ Finset.antidiagonal n, if i.2<n then
              PowerSeries.coeff i.1 (parameterPolynomial v : PowerSeries ℝ)*
                PowerSeries.coeff i.2 (parameterPolynomial v : PowerSeries ℝ)⁻¹ else 0) := by
      funext v
      rw [PowerSeries.coeff_inv]
    rw [he]
    by_cases hn : n=0
    · simp only [hn,ite_true]
      simpa only [Polynomial.constantCoeff_coe,parameter_coefficient] using
        (coefficientProjection q 0).differentiableAt.inv (by simpa only [←parameter_coefficient] using hθ)
    · simp only [hn,ite_false]
      apply DifferentiableAt.mul
      · apply DifferentiableAt.neg
        simpa only [Polynomial.constantCoeff_coe,parameter_coefficient] using
          (coefficientProjection q 0).differentiableAt.inv (by simpa only [←parameter_coefficient] using hθ)
      · apply DifferentiableAt.fun_sum
        intro i hi
        by_cases hlt : i.2 < n
        · simp only [hlt,ite_true]
          have hp : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin q) =>
              PowerSeries.coeff i.1 (parameterPolynomial v : PowerSeries ℝ)) θ := by
            simpa only [Polynomial.coeff_coe,parameter_coefficient] using
              (coefficientProjection q i.1).differentiableAt
          exact hp.mul (ih i.2 hlt)
        · simp only [hlt,ite_false]
          exact differentiableAt_const _


noncomputable def frozenScalar {q : ℕ} (r : ℕ → ℝ) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin q)) : ℝ := firKnownSignal (parameterPolynomial θ) r n

theorem frozen_scalar_differentiable {q : ℕ} (θ : EuclideanSpace ℝ (Fin q))
    (hθ : (parameterPolynomial θ).coeff 0 ≠ 0) (r : ℕ → ℝ) (n : ℕ) :
    DifferentiableAt ℝ (frozenScalar r n) θ := by
  unfold frozenScalar firKnownSignal causalConvolution
  apply DifferentiableAt.fun_sum
  intro j hj
  exact (inverse_coefficient_differentiable θ hθ (n-j)).mul_const (r j)

theorem parameter_coefficient_hasFDerivAt {q : ℕ} (θ : EuclideanSpace ℝ (Fin q)) (n : ℕ) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin q) => (parameterPolynomial v).coeff n)
      (coefficientProjection q n) θ := by
  simpa only [parameter_coefficient] using (coefficientProjection q n).hasFDerivAt

theorem frozen_scalar_equation {q : ℕ} (θ : EuclideanSpace ℝ (Fin q))
    (hθ : (parameterPolynomial θ).coeff 0 ≠ 0) (r : ℕ → ℝ) :
    (parameterPolynomial θ : PowerSeries ℝ)*PowerSeries.mk (fun n => frozenScalar r n θ)=PowerSeries.mk r := by
  exact inverse_forcing_power_series _ (by simpa only [Polynomial.constantCoeff_coe] using hθ) r

end Paper002.Moment
