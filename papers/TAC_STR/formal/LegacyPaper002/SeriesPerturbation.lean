import LegacyPaper002.ExponentialInverse
import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option autoImplicit false
open Polynomial
namespace Paper002

theorem neumann_coefficient_bound (G F U : PowerSeries ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hU : U=G-F*U) (hG : ∀ n, |PowerSeries.coeff n G| ≤ C)
    (hF : ∀ N, (∑ j ∈ Finset.range N, |PowerSeries.coeff j F|) ≤ 1/2) :
    ∀ n, |PowerSeries.coeff n U| ≤ 2*C := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra hn
    have hv : 2*C < |PowerSeries.coeff n U| := lt_of_not_ge hn
    have hmax (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
        |PowerSeries.coeff (n-j) U| ≤ |PowerSeries.coeff n U| := by
      by_cases hz : j=0
      · simp [hz]
      · have hjn := Finset.mem_range.mp hj
        exact (ih (n-j) (by omega)).trans hv.le
    have he := congrArg (PowerSeries.coeff n) hU
    simp only [map_sub,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
    have hb : |PowerSeries.coeff n U| ≤ C+|PowerSeries.coeff n U|/2 := by
      calc
        _ = |PowerSeries.coeff n G - ∑ j ∈ Finset.range (n+1), PowerSeries.coeff j F*PowerSeries.coeff (n-j) U| := congrArg abs he
        _ ≤ |PowerSeries.coeff n G|+|∑ j ∈ Finset.range (n+1), PowerSeries.coeff j F*PowerSeries.coeff (n-j) U| := abs_sub _ _
        _ ≤ C+∑ j ∈ Finset.range (n+1), |PowerSeries.coeff j F*PowerSeries.coeff (n-j) U| :=
          add_le_add (hG n) (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ C+∑ j ∈ Finset.range (n+1), |PowerSeries.coeff j F| * |PowerSeries.coeff n U| := by
          apply add_le_add_left
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hmax j hj) (abs_nonneg _)
        _ = C+(∑ j ∈ Finset.range (n+1), |PowerSeries.coeff j F|)*|PowerSeries.coeff n U| := by rw [Finset.sum_mul]
        _ ≤ C+|PowerSeries.coeff n U|/2 := by
          have h := mul_le_mul_of_nonneg_right (hF (n+1)) (abs_nonneg (PowerSeries.coeff n U))
          linarith
    linarith

theorem series_product_mass_bound (F G : PowerSeries ℝ)
    (hF : Summable (fun n => |PowerSeries.coeff n F|))
    (hG : Summable (fun n => |PowerSeries.coeff n G|)) (N : ℕ) :
    (∑ n ∈ Finset.range N, |PowerSeries.coeff n (F*G)|) ≤
      (∑' n, |PowerSeries.coeff n F|)*(∑' n, |PowerSeries.coeff n G|) := by
  have hs := summable_sum_mul_range_of_summable_norm' hF.norm hF hG.norm hG
  have he := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hF.norm hG.norm
  calc
    _ ≤ ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n+1), |PowerSeries.coeff j F| * |PowerSeries.coeff (n-j) G| := by
      apply Finset.sum_le_sum
      intro n hn
      rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (s := Finset.range (n+1)) (fun j => PowerSeries.coeff j F*PowerSeries.coeff (n-j) G)
    _ ≤ _ := he ▸ hs.sum_le_tsum _ (fun n _ => Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)))

theorem rescale_inverse_real (B : PowerSeries ℝ) (a : ℝ)
    (hB : PowerSeries.constantCoeff B ≠ 0) :
    PowerSeries.rescale a B⁻¹=(PowerSeries.rescale a B)⁻¹ := by
  let f := PowerSeries.rescale a
  have hc : PowerSeries.constantCoeff (f B) ≠ 0 := by
    have he : PowerSeries.constantCoeff (f B)=PowerSeries.constantCoeff B := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp only [f,PowerSeries.coeff_rescale,pow_zero,one_mul]
    rwa [he]
  have hm : f B*f B⁻¹=1 := by rw [← map_mul,B.mul_inv_cancel hB,map_one]
  calc
    f B⁻¹=1*f B⁻¹ := by rw [one_mul]
    _=((f B)⁻¹*f B)*f B⁻¹ := by rw [PowerSeries.inv_mul_cancel _ hc]
    _=(f B)⁻¹ := by rw [mul_assoc,hm,mul_one]

theorem inverse_perturbation_identity (B E : PowerSeries ℝ)
    (hB : PowerSeries.constantCoeff B ≠ 0)
    (hE : PowerSeries.constantCoeff (B+E) ≠ 0) :
    (B+E)⁻¹=B⁻¹-(B⁻¹*E)*(B+E)⁻¹ := by
  have h := congrArg (fun F : PowerSeries ℝ => B⁻¹*F) (PowerSeries.mul_inv_cancel (B+E) hE)
  dsimp only at h
  rw [← mul_assoc,mul_add,PowerSeries.inv_mul_cancel B hB,one_add_mul,mul_one] at h
  linear_combination h

theorem inverse_perturbation_exponential (B E : PowerSeries ℝ) (R : ℝ) (hR : 1 < R)
    (hB : PowerSeries.constantCoeff B ≠ 0)
    (hE : PowerSeries.constantCoeff (B+E) ≠ 0)
    (hG : Summable (fun n => |PowerSeries.coeff n B⁻¹| * R^n))
    (hε : Summable (fun n => |PowerSeries.coeff n E| * R^n))
    (hsmall : (∑' n, |PowerSeries.coeff n B⁻¹| * R^n)*(∑' n, |PowerSeries.coeff n E| * R^n) ≤ 1/2) :
    ∀ n, |PowerSeries.coeff n (B+E)⁻¹| ≤
      (2*(∑' j, |PowerSeries.coeff j B⁻¹| * R^j))*(R⁻¹)^n := by
  let f := PowerSeries.rescale R
  let G := f B⁻¹
  let F := f (B⁻¹*E)
  let U := f (B+E)⁻¹
  let C := ∑' n, |PowerSeries.coeff n B⁻¹| * R^n
  have hR0 : 0 < R := by linarith
  have hcoeff (T : PowerSeries ℝ) (n : ℕ) : |PowerSeries.coeff n (f T)|=|PowerSeries.coeff n T| * R^n := by
    simp only [f,PowerSeries.coeff_rescale,abs_mul,abs_pow,abs_of_pos hR0,mul_comm]
  have hGs : Summable (fun n => |PowerSeries.coeff n G|) := by simpa only [G,hcoeff] using hG
  have hEs : Summable (fun n => |PowerSeries.coeff n (f E)|) := by simpa only [hcoeff] using hε
  have hU : U=G-F*U := by
    have h := congrArg f (inverse_perturbation_identity B E hB hE)
    simpa only [map_sub,map_mul,U,G,F] using h
  have hF (N : ℕ) : (∑ j ∈ Finset.range N, |PowerSeries.coeff j F|) ≤ 1/2 := by
    have h := series_product_mass_bound G (f E) hGs hEs N
    have he : F=G*f E := by simp only [F,G,map_mul]
    rw [← he] at h
    simp only [G,hcoeff] at h
    exact h.trans hsmall
  have hb := neumann_coefficient_bound G F U C
    (tsum_nonneg (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hR0.le n))) hU
    (fun n => by simpa only [G,hcoeff] using hG.le_tsum n (fun j _ => mul_nonneg (abs_nonneg _) (pow_nonneg hR0.le j))) hF
  intro n
  have h := hb n
  simp only [U,hcoeff] at h
  rw [inv_pow,← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hR0 n)).mpr h

end Paper002
