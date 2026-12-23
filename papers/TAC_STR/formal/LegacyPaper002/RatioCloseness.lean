import LegacyPaper002.SeriesDecay

set_option autoImplicit false
open Polynomial
namespace Paper002

theorem product_coefficient_from_mass (F G : PowerSeries ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ n, |PowerSeries.coeff n G| ≤ C) (n : ℕ) :
    |PowerSeries.coeff n (F*G)| ≤ C*(∑ j ∈ Finset.range (n+1), |PowerSeries.coeff j F|) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), |PowerSeries.coeff j F*PowerSeries.coeff (n-j) G| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul,mul_comm C]
      exact mul_le_mul_of_nonneg_left (hG (n-j)) (abs_nonneg _))

theorem finite_polynomial_product_bound (E : Polynomial ℝ) (G : PowerSeries ℝ)
    (q : ℕ) (C ρ ε : ℝ) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hG : ∀ n, |PowerSeries.coeff n G| ≤ C*ρ^n)
    (hsupport : ∀ n, q ≤ n → E.coeff n=0) (hε : ∀ n, |E.coeff n| ≤ ε) (n : ℕ) :
    |PowerSeries.coeff n ((E : PowerSeries ℝ)*G)| ≤
      C*ε*(∑ j ∈ Finset.range q, (ρ⁻¹)^j)*ρ^n := by
  let f := PowerSeries.rescale ρ⁻¹
  have hcoeff (F : PowerSeries ℝ) (n : ℕ) : |PowerSeries.coeff n (f F)|=(ρ⁻¹)^n*|PowerSeries.coeff n F| := by
    simp only [f,PowerSeries.coeff_rescale,abs_mul,abs_pow,abs_of_pos (inv_pos.mpr hρ)]
  have hGs (n : ℕ) : |PowerSeries.coeff n (f G)| ≤ C := by
    rw [hcoeff]
    have h := mul_le_mul_of_nonneg_left (hG n) (pow_nonneg (inv_nonneg.mpr hρ.le) n)
    have he : (ρ⁻¹)^n*(C*ρ^n)=C := by rw [inv_pow];field_simp
    rwa [he] at h
  have h := product_coefficient_from_mass (f (E : PowerSeries ℝ)) (f G) C hC hGs n
  have hp : (∑ j ∈ Finset.range (n+1), |PowerSeries.coeff j (f (E : PowerSeries ℝ))|) ≤
      ε*(∑ j ∈ Finset.range q, (ρ⁻¹)^j) := by
    have hs := polynomial_weighted_summable E ρ⁻¹
    have ha := hs.sum_le_tsum (Finset.range (n+1)) (fun j _ => mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hρ.le) j))
    have hb := polynomial_perturbation_mass E q ρ⁻¹ ε (inv_nonneg.mpr hρ.le) hsupport hε
    simpa only [hcoeff,mul_comm] using ha.trans hb
  have hh := h.trans (mul_le_mul_of_nonneg_left hp hC)
  rw [← map_mul,hcoeff] at hh
  have hg := mul_le_mul_of_nonneg_right hh (pow_nonneg hρ.le n)
  have he : ((ρ⁻¹)^n*|PowerSeries.coeff n ((E : PowerSeries ℝ)*G)|)*ρ^n=|PowerSeries.coeff n ((E : PowerSeries ℝ)*G)| := by
    rw [inv_pow];field_simp
  rw [he] at hg
  convert hg using 1 <;> ring

theorem fir_uniform_ratio_close {q : ℕ} (b : Vec q)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn q b).map Complex.ofRealHom).eval z ≠ 0) :
    ∃ δ C ρ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ θ : Vec q, ‖WithLp.toLp 2 (θ-b)‖ ≤ δ → ∀ n : ℕ,
        |PowerSeries.coeff n ((Polynomial.ofFn q b : PowerSeries ℝ)*(Polynomial.ofFn q θ : PowerSeries ℝ)⁻¹)-
          (if n=0 then 1 else 0)| ≤ C*‖WithLp.toLp 2 (θ-b)‖*ρ^n := by
  obtain ⟨δ,U,ρ,hd,hU,hρ,hρ1,hu⟩ := fir_uniform_inverse_exponential b hB
  let S := ∑ j ∈ Finset.range q, (ρ⁻¹)^j
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => pow_nonneg (inv_nonneg.mpr hρ.le) j)
  refine ⟨δ,U*S,ρ,hd,mul_nonneg hU hS,hρ,hρ1,?_⟩
  intro θ hθ n
  let E := Polynomial.ofFn q θ-Polynomial.ofFn q b
  let G := (Polynomial.ofFn q θ : PowerSeries ℝ)⁻¹
  have h := finite_polynomial_product_bound E G q U ρ ‖WithLp.toLp 2 (θ-b)‖ hU hρ (hu θ hθ).2
    (fun j hj => by simp only [E,Polynomial.coeff_sub,Polynomial.ofFn_coeff_eq_zero_of_ge θ hj,Polynomial.ofFn_coeff_eq_zero_of_ge b hj,sub_self])
    (coefficient_polynomial_difference_bound b θ _ (norm_nonneg _) le_rfl) n
  have he : (Polynomial.ofFn q b : PowerSeries ℝ)*G-1= -(E : PowerSeries ℝ)*G := by
    have hi := PowerSeries.mul_inv_cancel (Polynomial.ofFn q θ : PowerSeries ℝ) (hu θ hθ).1
    dsimp only [G,E]
    rw [Polynomial.coe_sub]
    linear_combination hi
  have hc := congrArg (PowerSeries.coeff n) he
  simp only [map_sub,PowerSeries.coeff_one,neg_mul,map_neg] at hc
  rw [hc,abs_neg]
  convert h using 1 <;> dsimp only [S] <;> ring

theorem fir_uniform_analytic_coefficients {q : ℕ} (b : Vec q)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn q b).map Complex.ofRealHom).eval z ≠ 0) :
    ∃ δ C ρ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ θ : Vec q, ‖WithLp.toLp 2 (θ-b)‖ ≤ δ → ∀ n : ℕ,
        (|PowerSeries.coeff n ((Polynomial.ofFn q b : PowerSeries ℝ)*(Polynomial.ofFn q θ : PowerSeries ℝ)⁻¹)| +
          |PowerSeries.coeff n ((Polynomial.ofFn q b : PowerSeries ℝ)*((Polynomial.ofFn q θ : PowerSeries ℝ)⁻¹)^2)| ≤ C*ρ^n) ∧
        (|PowerSeries.coeff n ((Polynomial.ofFn q b : PowerSeries ℝ)*(Polynomial.ofFn q θ : PowerSeries ℝ)⁻¹)-
          (if n=0 then 1 else 0)| ≤ C*‖WithLp.toLp 2 (θ-b)‖*ρ^n) := by
  obtain ⟨δ₁,C₁,ρ₁,hd₁,hC₁,hρ₁,hρ₁1,hfirst⟩ := fir_uniform_ratio_coefficients b hB
  obtain ⟨δ₂,C₂,ρ₂,hd₂,hC₂,hρ₂,hρ₂1,hsecond⟩ := fir_uniform_ratio_close b hB
  let C := max C₁ C₂
  let ρ := max ρ₁ ρ₂
  have hC : 0 ≤ C := hC₁.trans (le_max_left _ _)
  have hρ : 0 < ρ := hρ₁.trans_le (le_max_left _ _)
  refine ⟨min δ₁ δ₂,C,ρ,lt_min hd₁ hd₂,hC,hρ,max_lt hρ₁1 hρ₂1,?_⟩
  intro θ hθ n
  constructor
  · exact (hfirst θ (hθ.trans (min_le_left _ _)) n).trans
      (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hρ₁.le (le_max_left _ _) n)
        (pow_nonneg hρ₁.le n) hC)
  · have hh := hsecond θ (hθ.trans (min_le_right _ _)) n
    have hc := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (norm_nonneg (WithLp.toLp 2 (θ-b)))
    exact hh.trans (mul_le_mul hc (pow_le_pow_left₀ hρ₂.le (le_max_right _ _) n)
      (pow_nonneg hρ₂.le n) (mul_nonneg hC (norm_nonneg _)))

end Paper002
