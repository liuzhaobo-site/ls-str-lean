import LegacyPaper002.FiniteHistory
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option autoImplicit false

namespace Paper002

open Polynomial

noncomputable def linearInverseSeries (z : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => -(z⁻¹) ^ (n + 1))

theorem linear_inverse_identity (z : ℂ) (hz : z ≠ 0) :
    (PowerSeries.X - PowerSeries.C z) * linearInverseSeries z = 1 := by
  ext n
  cases n with
  | zero =>
    simp [sub_mul, linearInverseSeries, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, hz]
  | succ n =>
    simp only [sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      linearInverseSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, if_false]
    have hpow : z * (z⁻¹) ^ (n + 1 + 1) = (z⁻¹) ^ (n + 1) := by
      rw [pow_succ]
      calc
        z * ((z⁻¹) ^ (n + 1) * z⁻¹) = (z * z⁻¹) * (z⁻¹) ^ (n + 1) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hz, one_mul]
    linear_combination hpow

theorem linear_inverse_summable (z : ℂ) (hz : 1 < ‖z‖) :
    Summable (fun n => ‖PowerSeries.coeff n ((PowerSeries.X - PowerSeries.C z)⁻¹)‖) := by
  have hz0 : z ≠ 0 := by intro h; norm_num [h] at hz
  have hconst : PowerSeries.constantCoeff (PowerSeries.X - PowerSeries.C z) ≠ 0 := by
    simpa using neg_ne_zero.mpr hz0
  have heq : linearInverseSeries z = (PowerSeries.X - PowerSeries.C z)⁻¹ := by
    calc
      linearInverseSeries z = 1 * linearInverseSeries z := by rw [one_mul]
      _ = (((PowerSeries.X - PowerSeries.C z)⁻¹) * (PowerSeries.X - PowerSeries.C z)) *
          linearInverseSeries z := by rw [PowerSeries.inv_mul_cancel _ hconst]
      _ = _ := by rw [mul_assoc, linear_inverse_identity z hz0, mul_one]
  have hinv : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact (inv_lt_one₀ (by linarith : 0 < ‖z‖)).mpr hz
  have hsum := (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (norm_nonneg (z⁻¹)) hinv)
  simpa only [← heq, linearInverseSeries, PowerSeries.coeff_mk, norm_neg, norm_pow] using hsum

theorem power_series_product_summable (F G : PowerSeries ℂ)
    (hF : Summable (fun n => ‖PowerSeries.coeff n F‖))
    (hG : Summable (fun n => ‖PowerSeries.coeff n G‖)) :
    Summable (fun n => ‖PowerSeries.coeff n (F * G)‖) := by
  simpa only [PowerSeries.coeff_mul] using
    summable_norm_sum_mul_antidiagonal_of_summable_norm hF hG

theorem minimum_phase_complex_inverse_summable (B : Polynomial ℂ)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → B.eval z ≠ 0) :
    Summable (fun n => ‖PowerSeries.coeff n (B : PowerSeries ℂ)⁻¹‖) := by
  have hmain : ∀ d : ℕ, ∀ P : Polynomial ℂ, P.natDegree = d →
      (∀ z : ℂ, ‖z‖ ≤ 1 → P.eval z ≠ 0) →
      Summable (fun n => ‖PowerSeries.coeff n (P : PowerSeries ℂ)⁻¹‖) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro P hd hP
      by_cases hd0 : d = 0
      · have hp0 := Polynomial.eq_C_of_natDegree_eq_zero (hd.trans hd0)
        rw [hp0, Polynomial.coe_C, PowerSeries.C_inv]
        simp only [PowerSeries.coeff_C, apply_ite, norm_zero]
        exact (hasSum_ite_eq 0 _).summable
      · have hdpos : 0 < P.natDegree := by omega
        obtain ⟨z, hz⟩ := Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.mp hdpos)
        have hzout : 1 < ‖z‖ := by
          by_contra h
          exact hP z (le_of_not_gt h) hz
        obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hz
        have hP0 : P ≠ 0 := by
          intro hp
          have := hP 0 (by simp)
          simpa [hp] using this
        have hQ0 : Q ≠ 0 := by intro h; simp [h] at hQ; exact hP0 hQ
        have hdeg : Q.natDegree < d := by
          have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hQ0
          rw [← hQ, Polynomial.natDegree_X_sub_C, hd] at hmul
          omega
        have hQphase : ∀ t : ℂ, ‖t‖ ≤ 1 → Q.eval t ≠ 0 := by
          intro t ht hzero
          apply hP t ht
          rw [hQ, Polynomial.eval_mul, hzero, mul_zero]
        have hqs := ih Q.natDegree hdeg Q rfl hQphase
        rw [hQ, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C,
          PowerSeries.mul_inv_rev]
        exact power_series_product_summable _ _ hqs (linear_inverse_summable z hzout)
  exact hmain B.natDegree B rfl hB

theorem complex_map_inverse (B : PowerSeries ℝ) (hB : PowerSeries.constantCoeff B ≠ 0) :
    PowerSeries.map Complex.ofRealHom B⁻¹ = (PowerSeries.map Complex.ofRealHom B)⁻¹ := by
  let f := PowerSeries.map Complex.ofRealHom
  have hconst : PowerSeries.constantCoeff (f B) ≠ 0 := by
    change (Complex.ofReal (PowerSeries.constantCoeff B)) ≠ 0
    exact_mod_cast hB
  have hmul : f B * f B⁻¹ = 1 := by
    rw [← map_mul, B.mul_inv_cancel hB, map_one]
  calc
    f B⁻¹ = 1 * f B⁻¹ := by rw [one_mul]
    _ = ((f B)⁻¹ * f B) * f B⁻¹ := by rw [PowerSeries.inv_mul_cancel _ hconst]
    _ = (f B)⁻¹ := by rw [mul_assoc, hmul, mul_one]

theorem minimum_phase_real_inverse_summable (B : Polynomial ℝ)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → (B.map Complex.ofRealHom).eval z ≠ 0) :
    Summable (fun n => |PowerSeries.coeff n (B : PowerSeries ℝ)⁻¹|) := by
  have hconst : PowerSeries.constantCoeff (B : PowerSeries ℝ) ≠ 0 := by
    have hz := hB 0 (by simp)
    simpa [← Polynomial.coeff_zero_eq_eval_zero] using hz
  have hcomplex := minimum_phase_complex_inverse_summable (B.map Complex.ofRealHom) hB
  have hmap := complex_map_inverse (B : PowerSeries ℝ) hconst
  rw [Polynomial.polynomial_map_coe, ← hmap] at hcomplex
  simpa only [PowerSeries.coeff_map, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs] using hcomplex

theorem minimum_phase_history_energy (p q : ℕ) (a b : ℕ → ℝ)
    (y u : ℤ → ℝ) (B : Polynomial ℝ)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → (B.map Complex.ofRealHom).eval z ≠ 0) :
    let H := initialCorrection p q a b y u
    let h := causalConvolution (fun n => PowerSeries.coeff n (B : PowerSeries ℝ)⁻¹) H
    (B : PowerSeries ℝ) * PowerSeries.mk h = PowerSeries.mk H ∧
      Summable (fun n => h n ^ 2) := by
  have hconst : PowerSeries.constantCoeff (B : PowerSeries ℝ) ≠ 0 := by
    have hz := hB 0 (by simp)
    simpa [← Polynomial.coeff_zero_eq_eval_zero] using hz
  exact inverse_history_energy p q a b y u B hconst
    (minimum_phase_real_inverse_summable B hB)

noncomputable def inputPolynomial (q : ℕ) (b : ℕ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range q, Polynomial.C (b j) * Polynomial.X ^ j

theorem input_polynomial_action (q : ℕ) (b : ℕ → ℝ) (u : ℤ → ℝ) (n : ℕ) :
    PowerSeries.coeff n ((inputPolynomial q b : PowerSeries ℝ) *
      PowerSeries.mk (fun k : ℕ => u k)) =
      ∑ j ∈ Finset.range q, b j * nonnegativeExtension u ((n : ℤ) - j) := by
  have heq : (inputPolynomial q b : PowerSeries ℝ) =
      ∑ j ∈ Finset.range q, PowerSeries.C (b j) * PowerSeries.X ^ j := by
    change Polynomial.coeToPowerSeries.ringHom (∑ j ∈ Finset.range q,
      Polynomial.C (b j) * Polynomial.X ^ j) = _
    rw [map_sum]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  rw [heq, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases h : j ≤ n
  · rw [if_pos h, PowerSeries.coeff_mk, nonnegativeExtension, if_pos (by omega)]
    congr 2
    omega
  · rw [if_neg h, nonnegativeExtension, if_neg (by omega), mul_zero]

theorem arx_series_initial_correction (p q : ℕ) (a b : ℕ → ℝ)
    (y u : ℤ → ℝ) (w : ℕ → ℝ)
    (hplant : ∀ n : ℕ, y ((n : ℤ) + 1) + (∑ i ∈ Finset.range p, a i * y ((n : ℤ) - i)) =
      (∑ j ∈ Finset.range q, b j * u ((n : ℤ) - j)) + w n) :
    (inputPolynomial q b : PowerSeries ℝ) * PowerSeries.mk (fun n : ℕ => u n) =
      PowerSeries.mk (fun n => positiveExtension y ((n : ℤ) + 1) +
        (∑ i ∈ Finset.range p, a i * positiveExtension y ((n : ℤ) - i)) - w n +
          initialCorrection p q a b y u n) := by
  ext n
  rw [input_polynomial_action, PowerSeries.coeff_mk]
  exact initial_correction_plant_identity p q a b y u w n (hplant n)

theorem arx_finite_history_decomposition (p q : ℕ) (a b : ℕ → ℝ)
    (y u : ℤ → ℝ) (w : ℕ → ℝ)
    (hplant : ∀ n : ℕ, y ((n : ℤ) + 1) + (∑ i ∈ Finset.range p, a i * y ((n : ℤ) - i)) =
      (∑ j ∈ Finset.range q, b j * u ((n : ℤ) - j)) + w n)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((inputPolynomial q b).map Complex.ofRealHom).eval z ≠ 0) :
    let B : PowerSeries ℝ := inputPolynomial q b
    let F : ℕ → ℝ := fun n => positiveExtension y ((n : ℤ) + 1) +
      (∑ i ∈ Finset.range p, a i * positiveExtension y ((n : ℤ) - i)) - w n
    let h := causalConvolution (fun n => PowerSeries.coeff n B⁻¹)
      (initialCorrection p q a b y u)
    (∀ n : ℕ, u n = PowerSeries.coeff n (B⁻¹ * PowerSeries.mk F) + h n) ∧
      Summable (fun n => |h n|) ∧ Summable (fun n => h n ^ 2) := by
  let B : PowerSeries ℝ := inputPolynomial q b
  let F : ℕ → ℝ := fun n => positiveExtension y ((n : ℤ) + 1) +
    (∑ i ∈ Finset.range p, a i * positiveExtension y ((n : ℤ) - i)) - w n
  let H := initialCorrection p q a b y u
  let h := causalConvolution (fun n => PowerSeries.coeff n B⁻¹) H
  have hconst : PowerSeries.constantCoeff B ≠ 0 := by
    have hz := hB 0 (by simp)
    simpa [B, ← Polynomial.coeff_zero_eq_eval_zero] using hz
  have hfilter := minimum_phase_history_energy p q a b y u (inputPolynomial q b) hB
  have hh : PowerSeries.mk h = B⁻¹ * PowerSeries.mk H :=
    inverse_forcing_unique B (PowerSeries.mk h) (PowerSeries.mk H) hconst hfilter.1
  have hmk : PowerSeries.mk (fun n => F n + H n) = PowerSeries.mk F + PowerSeries.mk H := by
    ext n
    simp only [map_add, PowerSeries.coeff_mk]
  have hU : PowerSeries.mk (fun n : ℕ => u n) = B⁻¹ * PowerSeries.mk F + PowerSeries.mk h := by
    have hp := inverse_forcing_unique B _ _ hconst (arx_series_initial_correction p q a b y u w hplant)
    change PowerSeries.mk (fun n : ℕ => u n) = B⁻¹ * PowerSeries.mk (fun n => F n + H n) at hp
    rw [hmk, mul_add, ← hh] at hp
    exact hp
  have habs := finite_forcing_summable (max p (q - 1))
    (minimum_phase_real_inverse_summable (inputPolynomial q b) hB)
    (initial_correction_support p q a b y u)
  refine ⟨?_, habs, hfilter.2⟩
  intro n
  have hc := congrArg (PowerSeries.coeff n) hU
  simpa only [map_add, PowerSeries.coeff_mk] using hc

end Paper002
