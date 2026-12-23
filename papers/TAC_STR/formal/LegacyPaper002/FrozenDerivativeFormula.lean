import LegacyPaper002.FrozenDerivative
import LegacyPaper002.WeightedFilters

set_option autoImplicit false
open Matrix Polynomial Filter
open scoped Topology
namespace Paper002.Moment

theorem frozen_differentiated_equation {q : ℕ} (θ a : EuclideanSpace ℝ (Fin q))
    (hθ : (parameterPolynomial θ).coeff 0 ≠ 0) (r : ℕ → ℝ) :
    (parameterPolynomial θ : PowerSeries ℝ)*
        PowerSeries.mk (fun n => fderiv ℝ (frozenScalar r n) θ a)+
      (parameterPolynomial a : PowerSeries ℝ)*PowerSeries.mk (fun n => frozenScalar r n θ)=0 := by
  ext n
  have hn : ∀ᶠ v in 𝓝 θ, (parameterPolynomial v).coeff 0 ≠ 0 :=
    (parameter_coefficient_hasFDerivAt θ 0).continuousAt.eventually_ne hθ
  have he : (fun v : EuclideanSpace ℝ (Fin q) =>
      ∑ i ∈ Finset.antidiagonal n, (parameterPolynomial v).coeff i.1*frozenScalar r i.2 v)
        =ᶠ[𝓝 θ] (fun _ => r n) := by
    filter_upwards [hn] with v hv
    have hc := congrArg (PowerSeries.coeff n) (frozen_scalar_equation v hv r)
    simpa only [PowerSeries.coeff_mul,Polynomial.coeff_coe,PowerSeries.coeff_mk] using hc
  have hd := HasFDerivAt.fun_sum (u := Finset.antidiagonal n) (fun i _ =>
    (parameter_coefficient_hasFDerivAt θ i.1).mul (frozen_scalar_differentiable θ hθ r i.2).hasFDerivAt)
  have hz := congrArg (fun L : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ => L a)
    (hd.unique ((hasFDerivAt_const (r n) θ).congr_of_eventuallyEq he))
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.zero_apply] at hz
  simp only [map_add,PowerSeries.coeff_mul,Polynomial.coeff_coe,PowerSeries.coeff_mk,map_zero]
  rw [← Finset.sum_add_distrib]
  convert hz using 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [parameter_coefficient]
  ring

theorem frozen_derivative_series {q : ℕ} (θ a : EuclideanSpace ℝ (Fin q))
    (hθ : (parameterPolynomial θ).coeff 0 ≠ 0) (r : ℕ → ℝ) :
    PowerSeries.mk (fun n => fderiv ℝ (frozenScalar r n) θ a)=
      -((parameterPolynomial θ : PowerSeries ℝ)⁻¹)^2*
        (parameterPolynomial a : PowerSeries ℝ)*PowerSeries.mk r := by
  have he := frozen_differentiated_equation θ a hθ r
  have hh : (parameterPolynomial θ : PowerSeries ℝ)*PowerSeries.mk (fun n => fderiv ℝ (frozenScalar r n) θ a)=
      -(parameterPolynomial a : PowerSeries ℝ)*PowerSeries.mk (fun n => frozenScalar r n θ) := by
    linear_combination he
  rw [inverse_forcing_unique _ _ _ (by simpa only [Polynomial.constantCoeff_coe] using hθ) hh]
  change (parameterPolynomial θ : PowerSeries ℝ)⁻¹*
    (-(parameterPolynomial a : PowerSeries ℝ)*PowerSeries.mk (firKnownSignal (parameterPolynomial θ) r))=_
  rw [fir_signal_series]
  ring

theorem polynomial_signal_coefficient {q : ℕ} (a : Vec q) (f : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff n ((Polynomial.ofFn q a : PowerSeries ℝ)*PowerSeries.mk f)=
      (fun i : Fin q => if (i:ℕ) ≤ n then f (n-i) else 0) ⬝ᵥa := by
  have he : ((∑ i : Fin q, Polynomial.monomial (i:ℕ) (a i) : Polynomial ℝ) : PowerSeries ℝ)=
      ∑ i : Fin q, (Polynomial.monomial (i:ℕ) (a i) : PowerSeries ℝ) :=
    by simpa only [Polynomial.coeToPowerSeries.ringHom_apply] using
      (map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℝ))
        (fun i : Fin q => Polynomial.monomial (i:ℕ) (a i)) Finset.univ)
  rw [Polynomial.ofFn_eq_sum_monomial,he,Finset.sum_mul,map_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_C,
    Polynomial.coe_pow,Polynomial.coe_X,mul_assoc,PowerSeries.coeff_C_mul,←lag_coefficient]
  ring

theorem frozen_derivative_formula {q : ℕ} (B : Polynomial ℝ)
    (hB : PowerSeries.constantCoeff (B : PowerSeries ℝ) ≠ 0)
    (θ a : EuclideanSpace ℝ (Fin q)) (hθ : (parameterPolynomial θ).coeff 0 ≠ 0)
    (r : ℕ → ℝ) (n : ℕ) :
    fderiv ℝ (frozenScalar r n) θ a=
      -(causalVector (fun k => PowerSeries.coeff k ((B : PowerSeries ℝ)*
          ((parameterPolynomial θ : PowerSeries ℝ)⁻¹)^2)) (firKnownRegressor B r q) n ⬝ᵥWithLp.ofLp a) := by
  have hs := frozen_derivative_series θ a hθ r
  have hr : (B : PowerSeries ℝ)*PowerSeries.mk (firKnownSignal B r)=PowerSeries.mk r :=
    inverse_forcing_power_series _ hB r
  have he : PowerSeries.mk (fun n => fderiv ℝ (frozenScalar r n) θ a)=
      -((B : PowerSeries ℝ)*((parameterPolynomial θ : PowerSeries ℝ)⁻¹)^2)*
        ((parameterPolynomial a : PowerSeries ℝ)*PowerSeries.mk (firKnownSignal B r)) := by
    rw [hs,←hr]
    ring
  have hc := congrArg (PowerSeries.coeff n) he
  simp only [PowerSeries.coeff_mk,neg_mul,map_neg] at hc
  have hm : PowerSeries.mk (fun j => PowerSeries.coeff j
      ((parameterPolynomial a : PowerSeries ℝ)*PowerSeries.mk (firKnownSignal B r)))=
        (parameterPolynomial a : PowerSeries ℝ)*PowerSeries.mk (firKnownSignal B r) := by
    ext j
    exact PowerSeries.coeff_mk _ _
  have hg : PowerSeries.mk (fun k => PowerSeries.coeff k ((B : PowerSeries ℝ)*
      ((parameterPolynomial θ : PowerSeries ℝ)⁻¹)^2))=
      (B : PowerSeries ℝ)*((parameterPolynomial θ : PowerSeries ℝ)⁻¹)^2 := by
    ext j
    exact PowerSeries.coeff_mk _ _
  have hh : causalConvolution (fun k => PowerSeries.coeff k ((B : PowerSeries ℝ)*
      ((parameterPolynomial θ : PowerSeries ℝ)⁻¹)^2))
      (fun j => firKnownRegressor B r q j ⬝ᵥWithLp.ofLp a) n=
      causalVector (fun k => PowerSeries.coeff k ((B : PowerSeries ℝ)*
        ((parameterPolynomial θ : PowerSeries ℝ)⁻¹)^2)) (firKnownRegressor B r q) n ⬝ᵥWithLp.ofLp a := by
    unfold causalConvolution
    simp only [causalVector,sum_dotProduct,smul_dotProduct,smul_eq_mul]
    rw [←Finset.sum_range_reflect]
    simp only [Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro k hk
    have he : n-(n-k)=k := by have := Finset.mem_range.mp hk;omega
    rw [he]
  rw [←hh,causal_scalar_coefficient,hg]
  have hf : PowerSeries.mk (fun j => firKnownRegressor B r q j ⬝ᵥWithLp.ofLp a)=
      (parameterPolynomial a : PowerSeries ℝ)*PowerSeries.mk (firKnownSignal B r) := by
    ext j
    rw [PowerSeries.coeff_mk]
    exact (polynomial_signal_coefficient (WithLp.ofLp a) _ j).symm
  rw [hf]
  simpa only [causal_scalar_coefficient,hm] using hc

end Paper002.Moment
