import LegacyPaper002.StableInverse
import Mathlib.Algebra.Polynomial.Eval.Degree

set_option autoImplicit false
open Polynomial
namespace Paper002

theorem minimum_phase_complex_radius (B : Polynomial ℂ)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → B.eval z ≠ 0) :
    ∃ R : ℝ, 1 < R ∧ ∀ z : ℂ, ‖z‖ ≤ R → B.eval z ≠ 0 := by
  have hmain : ∀ d : ℕ, ∀ P : Polynomial ℂ, P.natDegree=d →
      (∀ z : ℂ, ‖z‖ ≤ 1 → P.eval z ≠ 0) →
      ∃ R : ℝ, 1 < R ∧ ∀ z : ℂ, ‖z‖ ≤ R → P.eval z ≠ 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro P hd hP
      by_cases hd0 : d=0
      · have hp0 := Polynomial.eq_C_of_natDegree_eq_zero (hd.trans hd0)
        refine ⟨2,by norm_num,?_⟩
        intro z hz
        have h := hP 0 (by simp)
        rw [hp0,Polynomial.eval_C] at h ⊢
        exact h
      · have hdpos : 0 < P.natDegree := by omega
        obtain ⟨z,hz⟩ := Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.mp hdpos)
        have hzout : 1 < ‖z‖ := by
          by_contra h
          exact hP z (le_of_not_gt h) hz
        obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hz
        have hP0 : P ≠ 0 := by
          intro hp
          have := hP 0 (by simp)
          simpa [hp] using this
        have hQ0 : Q ≠ 0 := by intro h;simp [h] at hQ;exact hP0 hQ
        have hdeg : Q.natDegree < d := by
          have hm := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hQ0
          rw [← hQ,Polynomial.natDegree_X_sub_C,hd] at hm
          omega
        have hQphase : ∀ t : ℂ, ‖t‖ ≤ 1 → Q.eval t ≠ 0 := by
          intro t ht hzero
          apply hP t ht
          rw [hQ,Polynomial.eval_mul,hzero,mul_zero]
        obtain ⟨R,hR,hQR⟩ := ih Q.natDegree hdeg Q rfl hQphase
        refine ⟨min R ((1+‖z‖)/2),lt_min hR (by linarith),?_⟩
        intro t ht
        rw [hQ,Polynomial.eval_mul]
        apply mul_ne_zero
        · simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_ne_zero]
          intro he
          have hsmall := ht.trans (min_le_right R ((1+‖z‖)/2))
          rw [he] at hsmall
          linarith
        · exact hQR t (ht.trans (min_le_left _ _))
  exact hmain B.natDegree B rfl hB

theorem rescale_polynomial_complex (B : Polynomial ℂ) (a : ℂ) :
    PowerSeries.rescale a (B : PowerSeries ℂ)=(B.comp (Polynomial.C a*Polynomial.X) : PowerSeries ℂ) := by
  ext n
  simp only [PowerSeries.coeff_rescale,Polynomial.coeff_coe,Polynomial.comp_C_mul_X_coeff]
  ring

theorem rescale_inverse_complex (B : PowerSeries ℂ) (a : ℂ)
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

theorem minimum_phase_complex_inverse_weighted (B : Polynomial ℂ)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → B.eval z ≠ 0) :
    ∃ R : ℝ, 1 < R ∧ Summable (fun n => ‖PowerSeries.coeff n (B : PowerSeries ℂ)⁻¹‖*R^n) := by
  obtain ⟨R,hR,hBR⟩ := minimum_phase_complex_radius B hB
  have hR0 : 0 ≤ R := by linarith
  have hc : PowerSeries.constantCoeff (B : PowerSeries ℂ) ≠ 0 := by
    have hz := hB 0 (by simp)
    simpa [← Polynomial.coeff_zero_eq_eval_zero] using hz
  have hs := minimum_phase_complex_inverse_summable (B.comp (Polynomial.C (R:ℂ)*Polynomial.X)) (by
    intro z hz
    rw [Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    apply hBR
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR0]
    exact (mul_le_mul_of_nonneg_left hz hR0).trans_eq (mul_one R))
  rw [← rescale_polynomial_complex,← rescale_inverse_complex _ _ hc] at hs
  refine ⟨R,hR,?_⟩
  simpa only [PowerSeries.coeff_rescale,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR0,mul_comm] using hs

theorem minimum_phase_real_inverse_weighted (B : Polynomial ℝ)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → (B.map Complex.ofRealHom).eval z ≠ 0) :
    ∃ R : ℝ, 1 < R ∧ Summable (fun n => |PowerSeries.coeff n (B : PowerSeries ℝ)⁻¹| *R^n) := by
  have hc : PowerSeries.constantCoeff (B : PowerSeries ℝ) ≠ 0 := by
    have hz := hB 0 (by simp)
    simpa [← Polynomial.coeff_zero_eq_eval_zero] using hz
  obtain ⟨R,hR,hs⟩ := minimum_phase_complex_inverse_weighted (B.map Complex.ofRealHom) hB
  have hmap := complex_map_inverse (B : PowerSeries ℝ) hc
  rw [Polynomial.polynomial_map_coe,← hmap] at hs
  refine ⟨R,hR,?_⟩
  simpa only [PowerSeries.coeff_map,Complex.ofRealHom_eq_coe,Complex.norm_real,Real.norm_eq_abs] using hs

theorem minimum_phase_real_inverse_exponential (B : Polynomial ℝ)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → (B.map Complex.ofRealHom).eval z ≠ 0) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ n : ℕ, |PowerSeries.coeff n (B : PowerSeries ℝ)⁻¹| ≤ C*ρ^n := by
  obtain ⟨R,hR,hs⟩ := minimum_phase_real_inverse_weighted B hB
  have hR0 : 0 < R := by linarith
  let C := ∑' n, |PowerSeries.coeff n (B : PowerSeries ℝ)⁻¹| *R^n
  refine ⟨C,R⁻¹,tsum_nonneg (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hR0.le n)),inv_pos.mpr hR0,(inv_lt_one₀ hR0).mpr hR,?_⟩
  intro n
  have h := hs.le_tsum n (fun k _ => mul_nonneg (abs_nonneg _) (pow_nonneg hR0.le k))
  rw [inv_pow,← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hR0 n)).mpr h

end Paper002
