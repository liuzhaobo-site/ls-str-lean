import Paper.ReferenceDerivative
import Paper.PhysicalStateDerivative
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GramCov.FrozenDerivative
open Matrix Polynomial PowerSeries Real Paper002.Moment SourceWeak
open scoped BigOperators Topology

noncomputable def physicalReferencePolynomials (p q : ℕ) (A B : ℝ[X]) : Fin (p+q)→ℝ[X] :=
  Fin.append (fun i : Fin p=>Polynomial.X^i.val*B)
    (fun i : Fin q=>Polynomial.X^i.val*A)

noncomputable def actualPhysicalReferenceCoefficient (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : RLS.Mat m)
    (j : ℕ) (e : Coordinates m (k+1)) : EuclideanSpace ℝ (Fin (p+q)) :=
  let x:=actualParameterMap p (q+1) m k Ac Bc S W e
  let H:=(1+D*Ac)*(D*Bc+Polynomial.ofFn (q+1) x.2)-D*Bc*(D*Ac+outputIncrement p x.1)
  WithLp.toLp 2 (fun i=>PowerSeries.coeff j
    ((physicalReferencePolynomials p q (1+D*Ac) (D*Bc) i : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹))

theorem actual_physical_reference_identity (p q m k : ℕ) (Dcommon Ac Bc : ℝ[X])
    (hTrueA : (1+Dcommon*Ac-1).natDegree≤p) (hTrueB : (Dcommon*Bc).natDegree<q+1)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : RLS.Mat m)
    (j : ℕ) (e : Coordinates m (k+1)) :
    actualPhysicalReferenceCoefficient p q m k Dcommon Ac Bc S W j e=
      referenceVectorCoefficient (actualBaseCoefficients p (q+1) (Dcommon*Bc))
        (actualDenominatorOperator p (q+1) m k (1+Dcommon*Ac) (Dcommon*Bc) Ac Bc S W)
        (physicalReferencePolynomials p q (1+Dcommon*Ac) (Dcommon*Bc)) j e := by
  have hden:=actual_annihilator_polynomial_affine p (q+1) (1+Dcommon*Ac) (Dcommon*Bc)
    hTrueA hTrueB (actualParameterMap p (q+1) m k Ac Bc S W) e
  have hAh:1+Dcommon*Ac+outputIncrement p (actualParameterMap p (q+1) m k Ac Bc S W e).1-1=
      Dcommon*Ac+outputIncrement p (actualParameterMap p (q+1) m k Ac Bc S W e).1:=by ring
  ext i
  simp only [actualPhysicalReferenceCoefficient,referenceVectorCoefficient,referenceCoefficient,
    PiLp.toLp_apply,affineDenominator,actualBaseCoefficients,actualDenominatorOperator]
  rw [hden,hAh]

theorem actual_uniform_physical_reference_derivative (p q m k : ℕ) (Dcommon Ac Bc : ℝ[X])
    (hTrueA : (1+Dcommon*Ac-1).natDegree≤p) (hTrueB : (Dcommon*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((Dcommon*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : RLS.Mat m) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧
      ∀e : Coordinates m (k+1),‖e‖≤δ→∀v : Coordinates m (k+1),∀j : ℕ,
      DifferentiableAt ℝ (actualPhysicalReferenceCoefficient p q m k Dcommon Ac Bc S W j) e ∧
      ‖fderiv ℝ (actualPhysicalReferenceCoefficient p q m k Dcommon Ac Bc S W j) e v‖≤C*ρ^j*‖v‖ := by
  let b:=actualBaseCoefficients p (q+1) (Dcommon*Bc)
  let D:=actualDenominatorOperator p (q+1) m k (1+Dcommon*Ac) (Dcommon*Bc) Ac Bc S W
  have hb:parameterPolynomial b=Dcommon*Bc:=by
    exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (show (Dcommon*Bc).natDegree<p+(q+1)-1+1 by omega)
  have hbase:∀z : ℂ,‖z‖≤1→((parameterPolynomial b).map Complex.ofRealHom).eval z≠0:=by
    simpa only [hb] using hmin
  obtain ⟨δ,C,ρ,hδ,hC,hρ,hρ1,h⟩:=uniform_reference_vector_derivative b D
    (physicalReferencePolynomials p q (1+Dcommon*Ac) (Dcommon*Bc)) hbase
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro e he v j
  have hfun:actualPhysicalReferenceCoefficient p q m k Dcommon Ac Bc S W j=
      referenceVectorCoefficient b D (physicalReferencePolynomials p q (1+Dcommon*Ac) (Dcommon*Bc)) j:=by
    funext x
    exact actual_physical_reference_identity p q m k Dcommon Ac Bc hTrueA hTrueB S W j x
  rw [hfun]
  exact h e he v j

end GramCov.FrozenDerivative
