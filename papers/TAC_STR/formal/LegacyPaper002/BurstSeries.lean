import LegacyPaper002.BurstImpulseCoordinates
import Mathlib.RingTheory.PowerSeries.Basic
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

noncomputable def impulseOutputPolynomial (p q : ℕ) (v : Vec (p+(q+1))) : ℝ[X] :=
  ∑ i : Fin p,Polynomial.C (v (Fin.castAdd (q+1) i))*Polynomial.X^(i.val+1)
noncomputable def impulseInputPolynomial (p q : ℕ) (v : Vec (p+(q+1))) : ℝ[X] :=
  ∑ j : Fin (q+1),Polynomial.C (v (Fin.natAdd p j))*Polynomial.X^j.val

theorem coe_impulse_output_polynomial (p q : ℕ) (v : Vec (p+(q+1))) :
    (impulseOutputPolynomial p q v : PowerSeries ℝ)=
      ∑ i : Fin p,PowerSeries.C (v (Fin.castAdd (q+1) i))*PowerSeries.X^(i.val+1) := by
  change Polynomial.coeToPowerSeries.ringHom (∑ i : Fin p,Polynomial.C (v (Fin.castAdd (q+1) i))*Polynomial.X^(i.val+1))=_
  rw [map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X]

theorem coe_impulse_input_polynomial (p q : ℕ) (v : Vec (p+(q+1))) :
    (impulseInputPolynomial p q v : PowerSeries ℝ)=
      ∑ j : Fin (q+1),PowerSeries.C (v (Fin.natAdd p j))*PowerSeries.X^j.val := by
  change Polynomial.coeToPowerSeries.ringHom (∑ j : Fin (q+1),Polynomial.C (v (Fin.natAdd p j))*Polynomial.X^j.val)=_
  rw [map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X]

theorem actual_impulse_pairing_series (p q : ℕ) (truth v : Vec (p+(q+1))) :
    PowerSeries.mk (fun n => actualInputImpulse p q truth n ⬝ᵥv)=
      (impulseOutputPolynomial p q v : PowerSeries ℝ)*PowerSeries.mk (actualImpulseOutput p q truth)+
        (impulseInputPolynomial p q v : PowerSeries ℝ) := by
  rw [coe_impulse_output_polynomial,coe_impulse_input_polynomial,Finset.sum_mul]
  ext n
  simp only [map_add,map_sum,PowerSeries.coeff_mk,mul_assoc,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_X_pow]
  rw [dotProduct,Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [actual_impulse_output_coordinate]
    split_ifs <;> ring
  · apply Finset.sum_congr rfl
    intro j hj
    rw [actual_impulse_input_coordinate]
    by_cases he : j.val=n
    · simp [he]
    · simp [he,Ne.symm he]

theorem actual_impulse_plant_series (p q : ℕ) (truth : Vec (p+(q+1))) :
    ((1-impulseOutputPolynomial p q truth : ℝ[X]) : PowerSeries ℝ)*
      PowerSeries.mk (actualImpulseOutput p q truth)=(impulseInputPolynomial p q truth : PowerSeries ℝ) := by
  have hh := actual_impulse_pairing_series p q truth truth
  change PowerSeries.mk (actualImpulseOutput p q truth)=_ at hh
  rw [Polynomial.coe_sub,Polynomial.coe_one]
  linear_combination hh

end Paper002.Moment.BurstWindow
