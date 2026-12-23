import LegacyPaper002.BurstSeries
import LegacyPaper002.BurstHGram
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

noncomputable def actualKernelNumerator (p q : ℕ) (truth v : Vec (p+(q+1))) : ℝ[X] :=
  (1-impulseOutputPolynomial p q truth)*impulseInputPolynomial p q v+
    impulseInputPolynomial p q truth*impulseOutputPolynomial p q v

theorem output_polynomial_ofFn (p q : ℕ) (v : Vec (p+(q+1))) :
    impulseOutputPolynomial p q v=Polynomial.X*Polynomial.ofFn p (fun i => v (Fin.castAdd (q+1) i)) := by
  rw [Polynomial.ofFn_eq_sum_monomial,Finset.mul_sum]
  simp only [impulseOutputPolynomial,←Polynomial.C_mul_X_pow_eq_monomial]
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_succ]
  ring

theorem input_polynomial_ofFn (p q : ℕ) (v : Vec (p+(q+1))) :
    impulseInputPolynomial p q v=Polynomial.ofFn (q+1) (fun j => v (Fin.natAdd p j)) := by
  rw [Polynomial.ofFn_eq_sum_monomial]
  simp only [impulseInputPolynomial,←Polynomial.C_mul_X_pow_eq_monomial]

theorem output_polynomial_zero_constant (p q : ℕ) (v : Vec (p+(q+1))) :
    (impulseOutputPolynomial p q v).coeff 0=0 := by
  rw [output_polynomial_ofFn]
  simp

theorem true_denominator_series_nonzero (p q : ℕ) (truth : Vec (p+(q+1))) :
    ((1-impulseOutputPolynomial p q truth : ℝ[X]) : PowerSeries ℝ)≠0 := by
  intro h
  have hh := congrArg (PowerSeries.coeff 0) h
  have hbad : (1:ℝ)=0 := by
    simpa only [Polynomial.coeff_coe,Polynomial.coeff_sub,Polynomial.coeff_one_zero,
      output_polynomial_zero_constant,sub_zero,map_zero] using hh
  exact one_ne_zero hbad

theorem actual_finite_kernel_iff_numerator_zero (p q : ℕ) (truth v : Vec (p+(q+1))) :
    (∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥv=0) ↔ actualKernelNumerator p q truth v=0 := by
  let A := 1-impulseOutputPolynomial p q truth
  let B := impulseInputPolynomial p q truth
  let O := impulseOutputPolynomial p q v
  let I := impulseInputPolynomial p q v
  let Y := PowerSeries.mk (actualImpulseOutput p q truth)
  let F := PowerSeries.mk (fun n => actualInputImpulse p q truth n ⬝ᵥv)
  have hpair : F=(O:PowerSeries ℝ)*Y+(I:PowerSeries ℝ) := actual_impulse_pairing_series p q truth v
  have hplant : (A:PowerSeries ℝ)*Y=(B:PowerSeries ℝ) := actual_impulse_plant_series p q truth
  have hN : (actualKernelNumerator p q truth v : PowerSeries ℝ)=
      (A:PowerSeries ℝ)*(I:PowerSeries ℝ)+(B:PowerSeries ℝ)*(O:PowerSeries ℝ) := by
    simp only [actualKernelNumerator,Polynomial.coe_add,Polynomial.coe_mul]
    rfl
  constructor
  · intro hz
    have hall : ∀ k,actualInputImpulse p q truth k ⬝ᵥv=0 := by
      have hh := actual_impulse_kernel_extension p q truth 1 v
        (by intro j hj;simpa using hz j hj)
      simpa using hh
    have hF : F=0 := by
      ext n
      simp only [F,PowerSeries.coeff_mk,map_zero,hall]
    apply Polynomial.coe_eq_zero_iff.mp
    rw [hN]
    calc
      (A:PowerSeries ℝ)*(I:PowerSeries ℝ)+(B:PowerSeries ℝ)*(O:PowerSeries ℝ)=
          (A:PowerSeries ℝ)*F := by rw [hpair,←hplant];ring
      _=0 := by rw [hF,mul_zero]
  · intro hz
    have hn : (actualKernelNumerator p q truth v : PowerSeries ℝ)=0 := by rw [hz,Polynomial.coe_zero]
    rw [hN] at hn
    have hAF : (A:PowerSeries ℝ)*F=0 := by
      calc
        (A:PowerSeries ℝ)*F=(A:PowerSeries ℝ)*(I:PowerSeries ℝ)+(B:PowerSeries ℝ)*(O:PowerSeries ℝ) := by
          rw [hpair,←hplant];ring
        _=0 := hn
    have hF : F=0 := (mul_eq_zero.mp hAF).resolve_left (true_denominator_series_nonzero p q truth)
    intro j hj
    have hh := congrArg (PowerSeries.coeff j) hF
    simpa only [F,PowerSeries.coeff_mk,map_zero] using hh

theorem actual_transformed_kernel_iff_numerator_zero (p q : ℕ) (truth : Vec (p+(q+1)))
    (Γ : Mat (p+(q+1))) (v : Vec (p+(q+1))) :
    (∀ j<p+(q+1),(Γᵀ*ᵥactualInputImpulse p q truth j) ⬝ᵥv=0) ↔
      actualKernelNumerator p q truth (Γ*ᵥv)=0 := by
  simpa only [transpose_mulVec_dot] using actual_finite_kernel_iff_numerator_zero p q truth (Γ*ᵥv)

theorem actual_projection_kernel_iff_numerator_zero (p q : ℕ) (truth : Vec (p+(q+1)))
    (Γ : Mat (p+(q+1))) (v : Vec (p+(q+1))) :
    rangeProjection (actualImpulseGram p q truth Γ (p+(q+1)))
      (actual_impulse_gram_positive p q truth Γ (p+(q+1)))*ᵥv=0 ↔
        actualKernelNumerator p q truth (Γ*ᵥv)=0 := by
  rw [range_projection_kernel,actual_impulse_gram_kernel,actual_transformed_kernel_iff_numerator_zero]

end Paper002.Moment.BurstWindow
