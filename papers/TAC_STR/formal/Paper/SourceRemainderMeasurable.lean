import Paper.StoppedPredictability
import Paper.B2JointApplication
set_option autoImplicit false
set_option maxHeartbeats 7000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators ENNReal ProbabilityTheory
namespace GramCov.LocalEnergy

theorem fixed_polynomial_filter_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ[X]) (v : ℤ→Ω→ℝ) (hv : ∀z,Measurable (v z)) (n : ℤ) :
    Measurable (fun ω=>polynomialFilter P (fun z=>v z ω) n) := by
  simp_rw [polynomial_filter_finite_order P.natDegree P _ n le_rfl]
  exact Finset.measurable_fun_sum Finset.univ (fun j hj=>(hv _).const_mul (P.coeff j.val))

theorem frozen_ce_signal_measurable {Ω : Type*} [MeasurableSpace Ω]
    (p q d : ℕ) (A B : ℝ[X]) (T : Vec d →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ)))
    (f : Ω→Vec d) (hf : Measurable f) (Y U R : ℤ→Ω→ℝ)
    (hY : ∀z,Measurable (Y z)) (hU : ∀z,Measurable (U z)) (hR : ∀z,Measurable (R z)) (n : ℤ) :
    Measurable (fun ω=>frozenCEResidual (A+outputIncrement p (T (f ω)).1) (B+Polynomial.ofFn q (T (f ω)).2)
      (fun z=>Y z ω) (fun z=>U z ω) (fun z=>R z ω) n) := by
  have hbase : Measurable (fun ω=>frozenCEResidual A B (fun z=>Y z ω) (fun z=>U z ω) (fun z=>R z ω) n):=
    ((fixed_polynomial_filter_measurable B U hU n).sub (fixed_polynomial_filter_measurable (A-1) Y hY n)).sub (hR n)
  have hparam : Measurable (fun ω=>signedParameterEquiv p q (T (f ω))):=
    ((LinearMap.toContinuousLinearMap ((signedParameterEquiv p q).toLinearMap.comp T)).continuous.measurable.comp hf)
  have hphi : Measurable (fun ω=>signalRegressor p q (fun z=>Y z ω) (fun z=>U z ω) n):=by
    apply measurable_pi_lambda
    intro a
    cases a with
    | inl i=>exact hY _
    | inr i=>exact hU _
  have hpair : Measurable (fun ω=>signedParameterEquiv p q (T (f ω)) ⬝ᵥsignalRegressor p q (fun z=>Y z ω) (fun z=>U z ω) n):=by
    exact Finset.measurable_fun_sum Finset.univ (fun a ha=>((measurable_pi_apply a).comp hparam).mul ((measurable_pi_apply a).comp hphi))
  simpa only [frozen_ce_signal_affine,Pi.add_apply] using hbase.add hpair

theorem varying_annihilator_filter_measurable {Ω : Type*} [MeasurableSpace Ω]
    (p q d : ℕ) (A B : ℝ[X]) (hA : (A-1).natDegree≤p) (hB : B.natDegree<q)
    (T : Vec d →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ))) (f : Ω→Vec d) (hf : Measurable f)
    (v : ℤ→Ω→ℝ) (hv : ∀z,Measurable (v z)) (n : ℤ) :
    Measurable (fun ω=>polynomialFilter (A*(B+Polynomial.ofFn q (T (f ω)).2)-B*(A+outputIncrement p (T (f ω)).1-1))
      (fun z=>v z ω) n) := by
  let b:=p+q-1
  have hcoeff : Measurable (fun ω=>WithLp.toLp 2 (fun j : Fin (b+1)=>
      (A*(B+Polynomial.ofFn q (T (f ω)).2)-B*(A+outputIncrement p (T (f ω)).1-1)).coeff j.val)):=by
    simp_rw [actual_annihilator_coefficients_affine]
    exact measurable_const.add ((annihilatorIncrementOperator b p q A B T).continuous.measurable.comp hf)
  simp_rw [polynomial_filter_finite_order b _ _ n (actual_annihilator_degree p q A B hA hB _)]
  apply Finset.measurable_fun_sum Finset.univ
  intro j hj
  exact (((PiLp.continuous_apply 2 (fun _ : Fin (b+1)=>ℝ) j).measurable.comp hcoeff).mul (hv _))

theorem actual_annihilator_remainder_measurable {Ω : Type*} [MeasurableSpace Ω]
    (p q d : ℕ) (A B : ℝ[X]) (hA : (A-1).natDegree≤p) (hB : B.natDegree<q)
    (T : Vec d →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ))) (e : ℕ→Ω→Vec d) (he : ∀j,Measurable (e j))
    (Y U R : ℤ→Ω→ℝ) (hY : ∀z,Measurable (Y z)) (hU : ∀z,Measurable (U z)) (hR : ∀z,Measurable (R z)) (t : ℕ) :
    Measurable (fun ω=>actualAnnihilatorRemainderPair p q d A B T (fun j=>e j ω)
      (fun z=>Y z ω) (fun z=>U z ω) (fun z=>R z ω) t) := by
  let f:=e (t-(p+q-1))
  let Γ:=((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'
  let r:=fun z ω=>frozenCEResidual (A+outputIncrement p (T (f ω)).1) (B+Polynomial.ofFn q (T (f ω)).2)
    (fun z=>Y z ω) (fun z=>U z ω) (fun z=>R z ω) z
  have hr (z : ℤ) : Measurable (r z):=frozen_ce_signal_measurable p q d A B T f (he _) Y U R hY hU hR z
  let zp:=fun ω=>Γᵀ*ᵥ(fun a=>polynomialFilter (rawReferencePolynomial p q A B a) (fun z=>r z ω) (t:ℤ))
  have hzp : Measurable zp:=by
    apply measurable_pi_lambda
    intro i
    change Measurable (fun ω=>∑a,Γ a i*polynomialFilter (rawReferencePolynomial p q A B a) (fun z=>r z ω) (t:ℤ))
    exact Finset.measurable_fun_sum Finset.univ (fun a ha=>(fixed_polynomial_filter_measurable _ r hr _).const_mul (Γ a i))
  have hfilter:=varying_annihilator_filter_measurable p q d A B hA hB T f (he _) r hr (t:ℤ)
  have hdot:=Paper002.measurable_dot_product _ f zp (he _) hzp
  exact hzp.prodMk (hfilter.sub hdot)
end GramCov.LocalEnergy
