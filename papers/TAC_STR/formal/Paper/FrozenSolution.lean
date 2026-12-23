import Paper.FrozenSignal
import Paper.PhysicalTransfer

set_option autoImplicit false
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak
open scoped BigOperators
namespace GramCov.FrozenTracking
open Paper002.Moment.BurstWindow

theorem frozen_reference_noise_solution (A B Ah Bh : ℝ[X]) (R W Y U : PowerSeries ℝ)
    (hH : PowerSeries.constantCoeff ((A*Bh-B*(Ah-1) : ℝ[X]) : PowerSeries ℝ)≠0)
    (hplant : (A : PowerSeries ℝ)*Y=(B : PowerSeries ℝ)*U+W)
    (hce : (Bh : PowerSeries ℝ)*U=((Ah-1 : ℝ[X]) : PowerSeries ℝ)*Y+R) :
    Y=((Bh : PowerSeries ℝ)*W+(B : PowerSeries ℝ)*R)*((A*Bh-B*(Ah-1) : ℝ[X]) : PowerSeries ℝ)⁻¹ ∧
    U=(((Ah-1 : ℝ[X]) : PowerSeries ℝ)*W+(A : PowerSeries ℝ)*R)*((A*Bh-B*(Ah-1) : ℝ[X]) : PowerSeries ℝ)⁻¹ := by
  let H:=((A*Bh-B*(Ah-1) : ℝ[X]) : PowerSeries ℝ)
  have hHi:=PowerSeries.inv_mul_cancel H hH
  simp only [Polynomial.coe_sub,Polynomial.coe_one] at hce
  have hy:H*Y=(Bh : PowerSeries ℝ)*W+(B : PowerSeries ℝ)*R:=by
    dsimp only [H]
    simp only [Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_one]
    linear_combination (Bh : PowerSeries ℝ)*hplant+(B : PowerSeries ℝ)*hce
  have hu:H*U=((Ah-1 : ℝ[X]) : PowerSeries ℝ)*W+(A : PowerSeries ℝ)*R:=by
    dsimp only [H]
    simp only [Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_one]
    linear_combination ((Ah : PowerSeries ℝ)-1)*hplant+(A : PowerSeries ℝ)*hce
  constructor
  · calc Y=H⁻¹*(H*Y):=by rw [←mul_assoc,hHi,one_mul]
         _=H⁻¹*((Bh : PowerSeries ℝ)*W+(B : PowerSeries ℝ)*R):=by rw [hy]
         _=_:=by ring
  · calc U=H⁻¹*(H*U):=by rw [←mul_assoc,hHi,one_mul]
         _=H⁻¹*(((Ah-1 : ℝ[X]) : PowerSeries ℝ)*W+(A : PowerSeries ℝ)*R):=by rw [hu]
         _=_:=by ring

theorem actual_fixed_series_solution (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ)
    (hθ : θ (Fin.natAdd p 0)≠0) :
    let A:=1-impulseOutputPolynomial p q truth
    let B:=impulseInputPolynomial p q truth
    let Ah:=1-impulseOutputPolynomial p q θ
    let Bh:=impulseInputPolynomial p q θ
    let H:=A*Bh-B*(Ah-1)
    PowerSeries.mk (fun j : ℕ=>fixedOutputSignal p q truth θ r w (j:ℤ))=
      ((Bh : PowerSeries ℝ)*PowerSeries.mk w+(B : PowerSeries ℝ)*PowerSeries.mk r)*(H : PowerSeries ℝ)⁻¹ ∧
    PowerSeries.mk (fun j : ℕ=>fixedInputSignal p q truth θ r w (j:ℤ))=
      (((Ah-1 : ℝ[X]) : PowerSeries ℝ)*PowerSeries.mk w+(A : PowerSeries ℝ)*PowerSeries.mk r)*(H : PowerSeries ℝ)⁻¹ := by
  dsimp only
  have hH : PowerSeries.constantCoeff (((1-impulseOutputPolynomial p q truth)*impulseInputPolynomial p q θ-
      impulseInputPolynomial p q truth*((1-impulseOutputPolynomial p q θ)-1) : ℝ[X]) : PowerSeries ℝ)≠0 := by
    have hi : (impulseInputPolynomial p q θ).coeff 0=θ (Fin.natAdd p 0) := by
      rw [input_polynomial_ofFn,Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ q)]
      rfl
    simpa only [Polynomial.constantCoeff_coe,Polynomial.coeff_sub,Polynomial.mul_coeff_zero,
      Polynomial.coeff_one_zero,output_polynomial_zero_constant,sub_zero,mul_one,one_mul,
      sub_self,mul_zero,hi] using hθ
  have hp:=fixed_series_equations p q truth θ r w hθ
  apply frozen_reference_noise_solution (1-impulseOutputPolynomial p q truth) (impulseInputPolynomial p q truth)
    (1-impulseOutputPolynomial p q θ) (impulseInputPolynomial p q θ) _ _ _ _ hH hp.1
  have he : (1-impulseOutputPolynomial p q θ)-1 = -impulseOutputPolynomial p q θ := by ring
  rw [he,Polynomial.coe_neg,neg_mul]
  linear_combination hp.2

end GramCov.FrozenTracking
