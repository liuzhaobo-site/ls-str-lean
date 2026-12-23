import Paper.QuotientDerivative
import Paper.B2WhitenedCoordinates
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GramCov.FrozenDerivative
open Matrix Polynomial PowerSeries Real SourceWeak Paper002.Moment
open scoped BigOperators Topology

noncomputable def actualParameterMap (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (W : RLS.Mat m) :
    Coordinates m (k+1) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)) where
  toFun e:=S (Wᵀ *ᵥWithLp.ofLp e.1)+weakCoefficientMap p q k Ac Bc (WithLp.ofLp e.2)
  map_add' e f:=by simp [Matrix.mulVec_add]; abel
  map_smul' a e:=by simp [Matrix.mulVec_smul]

noncomputable def actualNumeratorOperator (m : ℕ) (W : RLS.Mat m) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m+1)) :=
  LinearMap.toContinuousLinearMap {
    toFun β:=WithLp.toLp 2 (Polynomial.toFn (m+1) (Polynomial.X*Polynomial.ofFn m (Wᵀ *ᵥWithLp.ofLp β)))
    map_add' β γ:=by ext j;simp [Matrix.mulVec_add,mul_add,Polynomial.toFn]
    map_smul' a β:=by ext j;simp [Matrix.mulVec_smul,Polynomial.toFn]
  }

theorem actual_numerator_operator_polynomial (m : ℕ) (W : RLS.Mat m)
    (β : EuclideanSpace ℝ (Fin m)) :
    parameterPolynomial (actualNumeratorOperator m W β)=Polynomial.X*Polynomial.ofFn m (Wᵀ *ᵥWithLp.ofLp β) := by
  have hd:=output_increment_degree m (Wᵀ *ᵥWithLp.ofLp β)
  have hh:=Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt
    (show (Polynomial.X*Polynomial.ofFn m (Wᵀ *ᵥWithLp.ofLp β)).natDegree<m+1 by dsimp only [outputIncrement] at hd;omega)
  exact hh

theorem actual_annihilator_polynomial_affine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p q : ℕ) (A B : ℝ[X])
    (hA : (A-1).natDegree≤p) (hB : B.natDegree<q)
    (T : E →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (e : E) :
    parameterPolynomial (WithLp.toLp 2 (Polynomial.toFn (p+q-1+1) B)+
      annihilatorIncrementOperator (p+q-1) p q A B T e)=
      A*(B+Polynomial.ofFn q (T e).2)-B*(A+outputIncrement p (T e).1-1) := by
  have hc:=actual_annihilator_coefficients_affine (p+q-1) p q A B T e
  change parameterPolynomial ((WithLp.toLp 2 (fun j : Fin (p+q-1+1) => B.coeff j.val))+
    annihilatorIncrementOperator (p+q-1) p q A B T e)=_
  rw [←hc]
  exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt
    ((actual_annihilator_degree p q A B hA hB (T e)).trans_lt (Nat.lt_succ_self _))

theorem actual_numerator_independent (p q m k : ℕ) (Dcommon Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (W : RLS.Mat m) (e : Coordinates m (k+1)) :
    physicalNumerator Ac Bc (1+Dcommon*Ac+outputIncrement p (actualParameterMap p q m k Ac Bc S W e).1)
      (Dcommon*Bc+Polynomial.ofFn q (actualParameterMap p q m k Ac Bc S W e).2)=
      parameterPolynomial (actualNumeratorOperator m W e.1) := by
  let x:=S (Wᵀ *ᵥWithLp.ofLp e.1)
  let G:=Polynomial.ofFn (k+1) (WithLp.ofLp e.2)
  have hw:=weak_coefficient_realizes p q k Ac Bc hAc hA hB (WithLp.ofLp e.2)
  have hia:outputIncrement p (actualParameterMap p q m k Ac Bc S W e).1=outputIncrement p x.1+Ac*G:=by
    change outputIncrement p (x.1+(weakCoefficientMap p q k Ac Bc (WithLp.ofLp e.2)).1)=_
    have hadd (a b : Fin p→ℝ):outputIncrement p (a+b)=outputIncrement p a+outputIncrement p b:=by
      simp [outputIncrement,mul_add]
    rw [hadd,hw.1]
  have hib:Polynomial.ofFn q (actualParameterMap p q m k Ac Bc S W e).2=Polynomial.ofFn q x.2+Bc*G:=by
    change Polynomial.ofFn q (x.2+(weakCoefficientMap p q k Ac Bc (WithLp.ofLp e.2)).2)=_
    rw [map_add,hw.2]
  rw [hia,hib,actual_numerator_operator_polynomial]
  have hn:=whitened_strong_numerator p q m k Ac Bc hAc hA hB hsize S hS W (WithLp.ofLp e.1)
  have hp:=physical_numerator_independent_of_weak_error Dcommon Ac Bc (outputIncrement p x.1)
    (Polynomial.ofFn q x.2) G
  calc _=Bc*outputIncrement p x.1-Ac*Polynomial.ofFn q x.2:=by simpa only [add_assoc] using hp
       _=_:=hn

noncomputable def actualWeakCoefficient (p q m k : ℕ) (Dcommon Ac Bc : ℝ[X])
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (W : RLS.Mat m)
    (j : ℕ) (e : Coordinates m (k+1)) : ℝ :=
  let x:=actualParameterMap p q m k Ac Bc S W e
  let A:=1+Dcommon*Ac
  let B:=Dcommon*Bc
  let Ah:=A+outputIncrement p x.1
  let Bh:=B+Polynomial.ofFn q x.2
  PowerSeries.coeff j ((physicalNumerator Ac Bc Ah Bh : PowerSeries ℝ)*
    ((A*Bh-B*(Ah-1) : Polynomial ℝ) : PowerSeries ℝ)⁻¹)

noncomputable def actualBaseCoefficients (p q : ℕ) (B : ℝ[X]) :
    EuclideanSpace ℝ (Fin (p+q-1+1)) :=
  WithLp.toLp 2 (Polynomial.toFn (p+q-1+1) B)

noncomputable def actualDenominatorOperator (p q m k : ℕ) (A B Ac Bc : ℝ[X])
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (W : RLS.Mat m) :
    Coordinates m (k+1) →L[ℝ] EuclideanSpace ℝ (Fin (p+q-1+1)) :=
  annihilatorIncrementOperator (p+q-1) p q A B (actualParameterMap p q m k Ac Bc S W)

theorem actual_weak_quotient_identity (p q m k : ℕ) (Dcommon Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (hTrueA : (1+Dcommon*Ac-1).natDegree≤p) (hTrueB : (Dcommon*Bc).natDegree<q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (W : RLS.Mat m) (j : ℕ) (e : Coordinates m (k+1)) :
    actualWeakCoefficient p q m k Dcommon Ac Bc S W j e=
      quotientCoefficient (actualBaseCoefficients p q (Dcommon*Bc))
        (actualDenominatorOperator p q m k (1+Dcommon*Ac) (Dcommon*Bc) Ac Bc S W)
        (actualNumeratorOperator m W) j e := by
  have hden:=actual_annihilator_polynomial_affine p q (1+Dcommon*Ac) (Dcommon*Bc)
    hTrueA hTrueB (actualParameterMap p q m k Ac Bc S W) e
  have hnum:=actual_numerator_independent p q m k Dcommon Ac Bc hAc hA hB hsize S hS W e
  unfold actualWeakCoefficient quotientCoefficient affineDenominator strongNumerator
  change PowerSeries.coeff j ((physicalNumerator Ac Bc
    (1+Dcommon*Ac+outputIncrement p (actualParameterMap p q m k Ac Bc S W e).1)
    (Dcommon*Bc+Polynomial.ofFn q (actualParameterMap p q m k Ac Bc S W e).2) : PowerSeries ℝ)*
    ((_ : ℝ[X]) : PowerSeries ℝ)⁻¹)=_
  rw [actual_numerator_independent p q m k Dcommon Ac Bc hAc hA hB hsize S hS W e]
  congr 3
  exact congrArg (fun P : ℝ[X] => (P : PowerSeries ℝ)) hden.symm

theorem actual_uniform_weak_derivative (p q m k : ℕ) (Dcommon Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (hTrueA : (1+Dcommon*Ac-1).natDegree≤p) (hTrueB : (Dcommon*Bc).natDegree<q)
    (hmin : ∀z : ℂ, ‖z‖≤1 → ((Dcommon*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (W : RLS.Mat m) :
    ∃δ C ρ : ℝ, 0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧
      ∀e : Coordinates m (k+1), ‖e‖≤δ → ∀v : Coordinates m (k+1), ∀j : ℕ,
      |fderiv ℝ (actualWeakCoefficient p q m k Dcommon Ac Bc S W j) e v|≤
        C*ρ^j*(‖v.1‖+‖e.1‖*‖v.2‖) := by
  let b:=actualBaseCoefficients p q (Dcommon*Bc)
  let D:=actualDenominatorOperator p q m k (1+Dcommon*Ac) (Dcommon*Bc) Ac Bc S W
  let N:=actualNumeratorOperator m W
  have hb:parameterPolynomial b=Dcommon*Bc:=by
    exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (show (Dcommon*Bc).natDegree<p+q-1+1 by omega)
  have hbase:∀z : ℂ, ‖z‖≤1 → ((parameterPolynomial b).map Complex.ofRealHom).eval z≠0:=by
    simpa only [hb] using hmin
  obtain ⟨δ,C,ρ,hδ,hC,hρ,hρ1,h⟩:=uniform_quotient_derivative b D N hbase
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro e he v j
  have hfun:actualWeakCoefficient p q m k Dcommon Ac Bc S W j=quotientCoefficient b D N j:=by
    funext x
    exact actual_weak_quotient_identity p q m k Dcommon Ac Bc hAc hA hB hsize hTrueA hTrueB S hS W j x
  rw [hfun]
  exact h e he v j

end GramCov.FrozenDerivative
