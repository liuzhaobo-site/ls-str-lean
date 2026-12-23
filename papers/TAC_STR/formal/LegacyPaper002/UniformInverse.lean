import LegacyPaper002.SeriesPerturbation
import Mathlib.Algebra.Polynomial.OfFn
import LegacyPaper002.ClassicalLS

set_option autoImplicit false
open Polynomial
namespace Paper002

theorem polynomial_weighted_summable (B : Polynomial ℝ) (R : ℝ) :
    Summable (fun n => |PowerSeries.coeff n (B : PowerSeries ℝ)| * R^n) := by
  apply (summable_nat_add_iff (B.natDegree+1)).mp
  have hz : (fun n : ℕ => |PowerSeries.coeff (n+(B.natDegree+1)) (B : PowerSeries ℝ)| * R^(n+(B.natDegree+1)))=fun _ => (0:ℝ) := by
    funext n
    rw [Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),abs_zero,zero_mul]
  rw [hz]
  exact summable_zero

theorem polynomial_perturbation_mass (E : Polynomial ℝ) (q : ℕ) (R ε : ℝ)
    (hR : 0 ≤ R) (hsupport : ∀ n, q ≤ n → E.coeff n=0)
    (hε : ∀ n, |E.coeff n| ≤ ε) :
    (∑' n, |PowerSeries.coeff n (E : PowerSeries ℝ)| * R^n) ≤ ε*(∑ n ∈ Finset.range q, R^n) := by
  rw [tsum_eq_sum (s := Finset.range q) (fun n hn => by
    rw [Polynomial.coeff_coe,hsupport n (by simpa only [Finset.mem_range,not_lt] using hn),abs_zero,zero_mul])]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun n _ => by rw [Polynomial.coeff_coe];exact mul_le_mul_of_nonneg_right (hε n) (pow_nonneg hR n))

theorem uniform_polynomial_inverse_exponential (B : Polynomial ℝ) (q : ℕ)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → (B.map Complex.ofRealHom).eval z ≠ 0) :
    ∃ δ C ρ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ E : Polynomial ℝ, (∀ n, q ≤ n → E.coeff n=0) →
        (∀ n, |E.coeff n| ≤ δ) →
        PowerSeries.constantCoeff ((B+E : Polynomial ℝ) : PowerSeries ℝ) ≠ 0 ∧
        ∀ n, |PowerSeries.coeff n ((B+E : Polynomial ℝ) : PowerSeries ℝ)⁻¹| ≤ C*ρ^n := by
  obtain ⟨R,hR,hs⟩ := minimum_phase_real_inverse_weighted B hB
  have hR0 : 0 < R := by linarith
  have hc : B.coeff 0 ≠ 0 := by
    have hz := hB 0 (by simp)
    simpa [← Polynomial.coeff_zero_eq_eval_zero] using hz
  let G := ∑' n, |PowerSeries.coeff n (B : PowerSeries ℝ)⁻¹| * R^n
  let S := ∑ n ∈ Finset.range q, R^n
  have hG : 0 ≤ G := tsum_nonneg (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hR0.le n))
  have hS : 0 ≤ S := Finset.sum_nonneg (fun n _ => pow_nonneg hR0.le n)
  let δ := min (|B.coeff 0|/2) (1/(2*(G+1)*(S+1)))
  have hd : 0 < δ := lt_min (div_pos (abs_pos.mpr hc) (by norm_num))
    (div_pos zero_lt_one (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)))
  refine ⟨δ,2*G,R⁻¹,hd,by positivity,inv_pos.mpr hR0,(inv_lt_one₀ hR0).mpr hR,?_⟩
  intro E he hclose
  have hδb : δ ≤ |B.coeff 0|/2 := min_le_left _ _
  have hδs : δ ≤ 1/(2*(G+1)*(S+1)) := min_le_right _ _
  have hcE : (B+E).coeff 0 ≠ 0 := by
    intro hz
    rw [Polynomial.coeff_add] at hz
    have he0 : E.coeff 0= -B.coeff 0 := by linarith
    have hb := (hclose 0).trans hδb
    rw [he0,abs_neg] at hb
    have := abs_pos.mpr hc
    linarith
  have hcPS : PowerSeries.constantCoeff ((B+E : Polynomial ℝ) : PowerSeries ℝ) ≠ 0 := by
    simpa only [← PowerSeries.coeff_zero_eq_constantCoeff,Polynomial.coeff_coe] using hcE
  refine ⟨hcPS,?_⟩
  have hmass := polynomial_perturbation_mass E q R δ hR0.le he hclose
  have hprod : G*(∑' n, |PowerSeries.coeff n (E : PowerSeries ℝ)| * R^n) ≤ 1/2 := by
    have hm := mul_le_mul_of_nonneg_left hmass hG
    have hden : 0 < 2*(G+1)*(S+1) := by positivity
    have hcap := (le_div_iff₀ hden).mp hδs
    have hmon : G*S ≤ (G+1)*(S+1) := by nlinarith
    have h := mul_le_mul_of_nonneg_left hmon hd.le
    nlinarith only [hm,hcap,h]
  have h := inverse_perturbation_exponential (B : PowerSeries ℝ) (E : PowerSeries ℝ) R hR
    (by simpa only [← PowerSeries.coeff_zero_eq_constantCoeff,Polynomial.coeff_coe] using hc)
    (by simpa only [Polynomial.coe_add] using hcPS) hs (polynomial_weighted_summable E R) hprod
  simpa only [Polynomial.coe_add] using h

theorem coefficient_polynomial_difference_bound {q : ℕ} (b θ : Vec q) (δ : ℝ)
    (hδ : 0 ≤ δ) (hball : ‖WithLp.toLp 2 (θ-b)‖ ≤ δ) (n : ℕ) :
    |((Polynomial.ofFn q θ)-(Polynomial.ofFn q b)).coeff n| ≤ δ := by
  by_cases hn : n < q
  · rw [Polynomial.coeff_sub,Polynomial.ofFn_coeff_eq_val_of_lt θ hn,Polynomial.ofFn_coeff_eq_val_of_lt b hn]
    have h := PiLp.norm_apply_le (WithLp.toLp 2 (θ-b)) ⟨n,hn⟩
    have hh : |θ ⟨n,hn⟩-b ⟨n,hn⟩| ≤ ‖WithLp.toLp 2 (θ-b)‖ := by simpa only [Real.norm_eq_abs,Pi.sub_apply] using h
    exact hh.trans hball
  · rw [Polynomial.coeff_sub,Polynomial.ofFn_coeff_eq_zero_of_ge θ (by omega),Polynomial.ofFn_coeff_eq_zero_of_ge b (by omega),sub_self,abs_zero]
    exact hδ

theorem fir_uniform_inverse_exponential {q : ℕ} (b : Vec q)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn q b).map Complex.ofRealHom).eval z ≠ 0) :
    ∃ δ C ρ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ θ : Vec q, ‖WithLp.toLp 2 (θ-b)‖ ≤ δ →
        PowerSeries.constantCoeff (Polynomial.ofFn q θ : PowerSeries ℝ) ≠ 0 ∧
        ∀ n, |PowerSeries.coeff n (Polynomial.ofFn q θ : PowerSeries ℝ)⁻¹| ≤ C*ρ^n := by
  obtain ⟨δ,C,ρ,hd,hC,hρ,hρ1,hu⟩ := uniform_polynomial_inverse_exponential (Polynomial.ofFn q b) q hB
  refine ⟨δ,C,ρ,hd,hC,hρ,hρ1,?_⟩
  intro θ hb
  have h := hu (Polynomial.ofFn q θ-Polynomial.ofFn q b) (fun n hn => by
    rw [Polynomial.coeff_sub,Polynomial.ofFn_coeff_eq_zero_of_ge θ hn,Polynomial.ofFn_coeff_eq_zero_of_ge b hn,sub_self])
    (coefficient_polynomial_difference_bound b θ δ hd.le hb)
  have he : Polynomial.ofFn q b+(Polynomial.ofFn q θ-Polynomial.ofFn q b)=Polynomial.ofFn q θ := by abel
  rwa [he] at h

end Paper002
