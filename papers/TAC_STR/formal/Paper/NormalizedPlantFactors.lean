import Paper.SourceCoordinatesFull
import Paper.CanonicalError
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Set Paper002
open GramCov.SourceWeak
open scoped BigOperators
namespace GramCov.PlantData

-- main.tex:211-216. The actual normalized gcd exists from the original nonzero constant input coefficient.
theorem normalized_gcd_factors (A B : ℝ[X]) (hB0 : B.coeff 0≠0) :
    ∃D Ac Bc : ℝ[X],D.coeff 0=1 ∧ A-1=D*Ac ∧ B=D*Bc ∧
      Associated D (gcd (A-1) B) ∧ IsCoprime Ac Bc := by
  classical
  let G:=gcd (A-1) B
  obtain ⟨Aa,hAa⟩:=gcd_dvd_left (A-1) B
  obtain ⟨Ba,hBa⟩:=gcd_dvd_right (A-1) B
  have hG0 : G.coeff 0≠0:=by
    intro hz
    apply hB0
    rw [hBa,Polynomial.mul_coeff_zero]
    exact mul_eq_zero_of_left hz _
  let c:=G.coeff 0
  let D:=Polynomial.C c⁻¹*G
  let Ac:=Polynomial.C c*Aa
  let Bc:=Polynomial.C c*Ba
  have hc : c≠0:=hG0
  have hD0 : D.coeff 0=1:=by
    simp only [D,Polynomial.mul_coeff_zero,Polynomial.coeff_C_zero]
    exact inv_mul_cancel₀ hc
  have hcancel : Polynomial.C c⁻¹*Polynomial.C c=(1:ℝ[X]):=by
    rw [←Polynomial.C_mul,inv_mul_cancel₀ hc,Polynomial.C_1]
  have hFA : A-1=D*Ac:=by
    rw [hAa]
    dsimp only [D,Ac]
    calc
      G*Aa=(Polynomial.C c⁻¹*Polynomial.C c)*(G*Aa):=by rw [hcancel,one_mul]
      _=Polynomial.C c⁻¹*G*(Polynomial.C c*Aa):=by ring
  have hFB : B=D*Bc:=by
    rw [hBa]
    dsimp only [D,Bc]
    calc
      G*Ba=(Polynomial.C c⁻¹*Polynomial.C c)*(G*Ba):=by rw [hcancel,one_mul]
      _=Polynomial.C c⁻¹*G*(Polynomial.C c*Ba):=by ring
  have hGback : G=D*Polynomial.C c:=by
    dsimp only [D]
    calc
      G=(Polynomial.C c⁻¹*Polynomial.C c)*G:=by rw [hcancel,one_mul]
      _=Polynomial.C c⁻¹*G*Polynomial.C c:=by ring
  have hAssoc : Associated D G:=associated_of_dvd_dvd ⟨Polynomial.C c,hGback⟩
    ⟨Polynomial.C c⁻¹,by dsimp only [D];ring⟩
  have hD : D≠0:=by intro he;simp [he] at hD0
  refine ⟨D,Ac,Bc,hD0,hFA,hFB,hAssoc,?_⟩
  apply reduced_factors_coprime D Ac Bc hD
  simpa only [←hFA,←hFB,G] using hAssoc
end GramCov.PlantData
