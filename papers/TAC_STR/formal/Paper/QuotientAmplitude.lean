import Paper.ActualWeakDerivative

set_option autoImplicit false
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.FrozenDerivative GramCov.SourceWeak
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem uniform_quotient_amplitude {m a q n : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hmin : ∀z : ℂ,‖z‖≤1→((parameterPolynomial b).map Complex.ofRealHom).eval z≠0) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧ ∀e : Coordinates m a,‖e‖≤δ→∀j : ℕ,
      |quotientCoefficient b D N j e|≤C*ρ^j*‖e.1‖ := by
  obtain ⟨δ,U,V,ρ,hδ,hU,hV,hρ,hρ1,hinv⟩:=affine_inverse_uniform b D hmin
  let C:=U*‖N‖*(∑ i∈Finset.range n,(ρ⁻¹)^i)
  have hC : 0≤C:=mul_nonneg (mul_nonneg hU (norm_nonneg _))
    (Finset.sum_nonneg (fun i hi=>pow_nonneg (inv_nonneg.mpr hρ.le) _))
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro e he j
  have hcoef (i : ℕ) : |(strongNumerator N e).coeff i|≤‖N‖*‖e.1‖ :=
    (parameter_coefficient_norm_bound (N e.1) i).trans (N.le_opNorm e.1)
  have hsupport (i : ℕ) (hi : n ≤ i) : (strongNumerator N e).coeff i=0:=parameter_support (N e.1) i hi
  have hh:=Paper002.finite_polynomial_product_bound (strongNumerator N e)
    (affineDenominator b D e : PowerSeries ℝ)⁻¹ n U ρ (‖N‖*‖e.1‖) hU hρ
    (hinv e he).2.1 hsupport hcoef j
  exact hh.trans_eq (by dsimp only [C];ring)

theorem actual_weak_coefficient_amplitude (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧ ∀e : Coordinates m (k+1),‖e‖≤δ→∀j : ℕ,
      |actualWeakCoefficient p q m k D Ac Bc S W j e|≤C*ρ^j*‖e.1‖ := by
  let b:=actualBaseCoefficients p q (D*Bc)
  let D0:=actualDenominatorOperator p q m k (1+D*Ac) (D*Bc) Ac Bc S W
  let N:=actualNumeratorOperator m W
  have hb : parameterPolynomial b=D*Bc:=
    Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (show (D*Bc).natDegree<p+q-1+1 by omega)
  have hbase : ∀z : ℂ,‖z‖≤1→((parameterPolynomial b).map Complex.ofRealHom).eval z≠0:=by
    simpa only [hb] using hmin
  obtain ⟨δ,C,ρ,hδ,hC,hρ,hρ1,hg⟩:=uniform_quotient_amplitude b D0 N hbase
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro e he j
  rw [actual_weak_quotient_identity p q m k D Ac Bc hAc hA hB hsize hTrueA hTrueB S hS W j e]
  exact hg e he j

end GramCov.LocalEnergy
