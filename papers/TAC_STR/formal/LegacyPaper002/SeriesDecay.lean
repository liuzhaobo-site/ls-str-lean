import LegacyPaper002.UniformInverse

set_option autoImplicit false
open Polynomial
namespace Paper002

theorem power_series_product_exponential (F G : PowerSeries ℝ) (C D ρ : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hρ : 0 ≤ ρ)
    (hF : ∀ n, |PowerSeries.coeff n F| ≤ C*ρ^n)
    (hG : ∀ n, |PowerSeries.coeff n G| ≤ D*ρ^n) (n : ℕ) :
    |PowerSeries.coeff n (F*G)| ≤ (n+1)*C*D*ρ^n := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), |PowerSeries.coeff j F*PowerSeries.coeff (n-j) G| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (n+1), C*D*ρ^n := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      have he : C*ρ^j*(D*ρ^(n-j))=C*D*ρ^n := by
        rw [show C*ρ^j*(D*ρ^(n-j))=C*D*(ρ^j*ρ^(n-j)) by ring,← pow_add,Nat.add_sub_of_le (by have := Finset.mem_range.mp hj;omega)]
      rw [← he]
      exact mul_le_mul (hF j) (hG (n-j)) (abs_nonneg _) (mul_nonneg hC (pow_nonneg hρ j))
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one];ring

theorem polynomial_exponential_bound (B : Polynomial ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |PowerSeries.coeff n (B : PowerSeries ℝ)| ≤ C*ρ^n := by
  let C := ∑' n, |PowerSeries.coeff n (B : PowerSeries ℝ)| * (ρ⁻¹)^n
  have hs := polynomial_weighted_summable B ρ⁻¹
  refine ⟨C,tsum_nonneg (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hρ.le) n)),?_⟩
  intro n
  have h := mul_le_mul_of_nonneg_right (hs.le_tsum n (fun j _ => mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hρ.le) j))) (pow_nonneg hρ.le n)
  have he : |PowerSeries.coeff n (B : PowerSeries ℝ)| *(ρ⁻¹)^n*ρ^n=|PowerSeries.coeff n (B : PowerSeries ℝ)| := by rw [inv_pow,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hρ.ne'),mul_one]
  rwa [he] at h

theorem polynomial_prefactor_decay (ρ σ : ℝ) (hρ : 0 ≤ ρ) (hσ : 0 < σ) (hρσ : ρ < σ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, (n+1)*ρ^n ≤ M*σ^n := by
  let t := ρ/σ
  have ht : 0 ≤ t := div_nonneg hρ hσ.le
  have ht1 : t < 1 := (div_lt_one hσ).mpr hρσ
  have hs : Summable (fun n : ℕ => (n+1:ℝ)*t^n) := by
    simpa only [Nat.choose_one_right,Nat.cast_add,Nat.cast_one] using
      summable_choose_mul_geometric_of_norm_lt_one 1 (r := t) (by rwa [Real.norm_of_nonneg ht])
  let M := ∑' n : ℕ, (n+1:ℝ)*t^n
  refine ⟨M,tsum_nonneg (fun n => mul_nonneg (by positivity) (pow_nonneg ht n)),?_⟩
  intro n
  have h := mul_le_mul_of_nonneg_right (hs.le_tsum n (fun j _ => mul_nonneg (by positivity) (pow_nonneg ht j))) (pow_nonneg hσ.le n)
  have he : (n+1:ℝ)*t^n*σ^n=(n+1)*ρ^n := by
    dsimp only [t]
    rw [div_pow,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hσ.ne')]
  rwa [he] at h

theorem fir_uniform_ratio_coefficients {q : ℕ} (b : Vec q)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn q b).map Complex.ofRealHom).eval z ≠ 0) :
    ∃ δ C ρ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ θ : Vec q, ‖WithLp.toLp 2 (θ-b)‖ ≤ δ → ∀ n : ℕ,
        |PowerSeries.coeff n ((Polynomial.ofFn q b : PowerSeries ℝ)*(Polynomial.ofFn q θ : PowerSeries ℝ)⁻¹)| +
        |PowerSeries.coeff n ((Polynomial.ofFn q b : PowerSeries ℝ)*((Polynomial.ofFn q θ : PowerSeries ℝ)⁻¹)^2)| ≤ C*ρ^n := by
  obtain ⟨δ,U,ρ,hd,hU,hρ,hρ1,hu⟩ := fir_uniform_inverse_exponential b hB
  obtain ⟨B,hBC,hb⟩ := polynomial_exponential_bound (Polynomial.ofFn q b) ρ hρ
  let σ := (ρ+1)/2
  let τ := (σ+1)/2
  have hσ : 0 < σ := by dsimp only [σ];linarith
  have hρσ : ρ < σ := by dsimp only [σ];linarith
  have hσ1 : σ < 1 := by dsimp only [σ];linarith
  have hτ : 0 < τ := by dsimp only [τ];linarith
  have hστ : σ < τ := by dsimp only [τ];linarith
  have hτ1 : τ < 1 := by dsimp only [τ];linarith
  obtain ⟨M,hM,hm⟩ := polynomial_prefactor_decay ρ σ hρ.le hσ hρσ
  obtain ⟨N,hN,hn⟩ := polynomial_prefactor_decay σ τ hσ.le hτ hστ
  let D := B*U*M
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hBC hU) hM
  refine ⟨δ,D+D*U*N,τ,hd,add_nonneg hD (mul_nonneg (mul_nonneg hD hU) hN),hτ,hτ1,?_⟩
  intro θ hθ n
  have hi := (hu θ hθ).2
  have hfirst (n : ℕ) : |PowerSeries.coeff n ((Polynomial.ofFn q b : PowerSeries ℝ)*(Polynomial.ofFn q θ : PowerSeries ℝ)⁻¹)| ≤ D*σ^n := by
    have h := power_series_product_exponential _ _ B U ρ hBC hU hρ.le hb hi n
    have hh := mul_le_mul_of_nonneg_left (hm n) (mul_nonneg hBC hU)
    dsimp only [D]
    nlinarith only [h,hh]
  have hiσ (n : ℕ) : |PowerSeries.coeff n (Polynomial.ofFn q θ : PowerSeries ℝ)⁻¹| ≤ U*σ^n :=
    (hi n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρσ.le n) hU)
  have hsecond := power_series_product_exponential _ _ D U σ hD hU hσ.le hfirst hiσ n
  rw [mul_assoc,← pow_two] at hsecond
  have hsecond' : |PowerSeries.coeff n ((Polynomial.ofFn q b : PowerSeries ℝ)*((Polynomial.ofFn q θ : PowerSeries ℝ)⁻¹)^2)| ≤ D*U*N*τ^n := by
    have hh := mul_le_mul_of_nonneg_left (hn n) (mul_nonneg hD hU)
    nlinarith only [hsecond,hh]
  have hfirst' := (hfirst n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ.le hστ.le n) hD)
  nlinarith only [hfirst',hsecond']

end Paper002
