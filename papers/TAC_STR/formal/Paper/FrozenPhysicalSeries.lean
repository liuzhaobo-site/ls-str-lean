import Paper.FrozenHistorySeries
set_option autoImplicit false
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak
open scoped BigOperators
namespace GramCov.FrozenDerivative
open GramCov.FrozenTracking

theorem frozen_physical_series (p q : ℕ) (A B Ah Bh : ℝ[X]) (R W Y U : PowerSeries ℝ)
    (hH : PowerSeries.constantCoeff ((A*Bh-B*(Ah-1) : ℝ[X]) : PowerSeries ℝ)≠0)
    (hplant : (A : PowerSeries ℝ)*Y=(B : PowerSeries ℝ)*U+W)
    (hce : (Bh : PowerSeries ℝ)*U=((Ah-1 : ℝ[X]) : PowerSeries ℝ)*Y+R) :
    ∀i : Fin (p+q),historySeries p q Y U i=
      physicalNoiseSeries p q A B Ah Bh i*W+
      ((physicalReferencePolynomials p q A B i : PowerSeries ℝ)*
        ((A*Bh-B*(Ah-1) : ℝ[X]) : PowerSeries ℝ)⁻¹)*R := by
  obtain ⟨hY,hU⟩:=frozen_reference_noise_solution A B Ah Bh R W Y U hH hplant hce
  intro i
  rw [hY,hU]
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp only [historySeries,physicalNoiseSeries,physicalReferencePolynomials,Fin.append_left,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
    ring
  · simp only [historySeries,physicalNoiseSeries,physicalReferencePolynomials,Fin.append_right,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
    ring

theorem enlarge_geometric_bound (a C D ρ σ t : ℝ) (j : ℕ)
    (hC : 0≤C) (hCD : C≤D) (hρ : 0≤ρ) (hρσ : ρ≤σ) (ht : 0≤t)
    (ha : a≤C*ρ^j*t) : a≤D*σ^j*t := by
  exact ha.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hCD (pow_le_pow_left₀ hρ hρσ j) (pow_nonneg hρ j) (hC.trans hCD)) ht)
end GramCov.FrozenDerivative
