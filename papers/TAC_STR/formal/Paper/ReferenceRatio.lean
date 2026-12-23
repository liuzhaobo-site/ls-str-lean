import Paper.PhysicalResponse
import Paper.ActualReferenceDerivative

set_option autoImplicit false
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.FrozenDerivative GramCov.SourceWeak
open scoped BigOperators
namespace GramCov.LocalEnergy

noncomputable def referenceRatioCoefficient {m a q : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q)) (j : ℕ) (e : Coordinates m a) : ℝ:=
  PowerSeries.coeff j ((parameterPolynomial b : PowerSeries ℝ)*(affineDenominator b D e : PowerSeries ℝ)⁻¹)

theorem reference_ratio_uniform {m a q : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (hmin : ∀z : ℂ,‖z‖≤1→((parameterPolynomial b).map Complex.ofRealHom).eval z≠0) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧ ∀e : Coordinates m a,‖e‖≤δ→∀j : ℕ,
      |referenceRatioCoefficient b D j e|≤C*ρ^j := by
  obtain ⟨δ,U,V,ρ0,hδ,hU,hV,hρ0,hρ01,hinv⟩:=affine_inverse_uniform b D hmin
  obtain ⟨K,hK,hpoly⟩:=Paper002.polynomial_exponential_bound (parameterPolynomial b) ρ0 hρ0
  let ρ:=(ρ0+1)/2
  have hρ : 0<ρ:=by dsimp only [ρ];linarith
  have hρ1 : ρ<1:=by dsimp only [ρ];linarith
  have hρ01' : ρ0<ρ:=by dsimp only [ρ];linarith
  obtain ⟨M,hM,hdecay⟩:=Paper002.polynomial_prefactor_decay ρ0 ρ hρ0.le hρ hρ01'
  refine ⟨δ,K*U*M,ρ,hδ,mul_nonneg (mul_nonneg hK hU) hM,hρ,hρ1,?_⟩
  intro e he j
  have hp:=Paper002.power_series_product_exponential (parameterPolynomial b : PowerSeries ℝ)
    (affineDenominator b D e : PowerSeries ℝ)⁻¹ K U ρ0 hK hU hρ0.le hpoly (hinv e he).2.1 j
  have hm:=mul_le_mul_of_nonneg_left (hdecay j) (mul_nonneg hK hU)
  exact hp.trans (by nlinarith only [hm])

noncomputable def actualReferenceRatioCoefficient (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (j : ℕ) (e : Coordinates m (k+1)) : ℝ:=
  let x:=actualParameterMap p (q+1) m k Ac Bc S W e
  let H:=(1+D*Ac)*(D*Bc+Polynomial.ofFn (q+1) x.2)-D*Bc*(D*Ac+outputIncrement p x.1)
  PowerSeries.coeff j ((D*Bc : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹)

theorem actual_reference_ratio_uniform (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧ ∀e : Coordinates m (k+1),‖e‖≤δ→∀j : ℕ,
      |actualReferenceRatioCoefficient p q m k D Ac Bc S W j e|≤C*ρ^j := by
  let b:=actualBaseCoefficients p (q+1) (D*Bc)
  let D0:=actualDenominatorOperator p (q+1) m k (1+D*Ac) (D*Bc) Ac Bc S W
  have hb : parameterPolynomial b=D*Bc:=
    Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (show (D*Bc).natDegree<p+(q+1)-1+1 by omega)
  have hbase : ∀z : ℂ,‖z‖≤1→((parameterPolynomial b).map Complex.ofRealHom).eval z≠0:=by
    simpa only [hb] using hmin
  obtain ⟨δ,C,ρ,hδ,hC,hρ,hρ1,hg⟩:=reference_ratio_uniform b D0 hbase
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro e he j
  have hden:=actual_annihilator_polynomial_affine p (q+1) (1+D*Ac) (D*Bc)
    hTrueA hTrueB (actualParameterMap p (q+1) m k Ac Bc S W) e
  have ha : 1+D*Ac+outputIncrement p (actualParameterMap p (q+1) m k Ac Bc S W e).1-1=
      D*Ac+outputIncrement p (actualParameterMap p (q+1) m k Ac Bc S W e).1:=by ring
  have hb' : parameterPolynomial (WithLp.toLp 2 (Polynomial.toFn (p+(q+1)-1+1) (D*Bc)))=D*Bc:=hb
  have hi : actualReferenceRatioCoefficient p q m k D Ac Bc S W j e=referenceRatioCoefficient b D0 j e := by
    simp only [actualReferenceRatioCoefficient,referenceRatioCoefficient,hb,affineDenominator,
      b,D0,actualBaseCoefficients,actualDenominatorOperator]
    rw [hden,ha,hb',Polynomial.coe_mul]
  rw [hi]
  exact hg e he j

end GramCov.LocalEnergy
