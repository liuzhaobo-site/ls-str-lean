import LegacyPaper002.FrozenDerivativeFormula
import LegacyPaper002.UniformInverse
import Paper.B2FreezeRemainder
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GramCov.FrozenDerivative
open Matrix Polynomial PowerSeries Real
open Paper002.Moment
open scoped BigOperators Topology

abbrev Coordinates (m a : ℕ) := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin a)

noncomputable def affineDenominator {m a q : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q)) (e : Coordinates m a) : ℝ[X] :=
  parameterPolynomial (b+D e)
noncomputable def strongNumerator {m a n : ℕ}
    (N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) (e : Coordinates m a) : ℝ[X] :=
  parameterPolynomial (N e.1)
noncomputable def quotientCoefficient {m a q n : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (j : ℕ) (e : Coordinates m a) : ℝ :=
  PowerSeries.coeff j ((strongNumerator N e : PowerSeries ℝ)*(affineDenominator b D e : PowerSeries ℝ)⁻¹)

theorem denominator_coefficient_derivative {m a q : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q)) (e : Coordinates m a) (j : ℕ) :
    HasFDerivAt (fun x=> (affineDenominator b D x).coeff j)
      ((coefficientProjection q j).comp D) e := by
  simpa only [affineDenominator] using
    (parameter_coefficient_hasFDerivAt (b+D e) j).comp e (D.hasFDerivAt.const_add b)

theorem numerator_coefficient_derivative {m a n : ℕ}
    (N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (e : Coordinates m a) (j : ℕ) :
    HasFDerivAt (fun x=> (strongNumerator N x).coeff j)
      ((coefficientProjection n j).comp (N.comp (ContinuousLinearMap.fst ℝ _ _))) e := by
  simpa only [strongNumerator,Function.comp_apply] using
    (parameter_coefficient_hasFDerivAt (N e.1) j).comp e
      (N.hasFDerivAt.comp e (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt)

theorem quotient_coefficient_differentiable {m a q n : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (e : Coordinates m a) (he : (affineDenominator b D e).coeff 0≠0) (j : ℕ) :
    DifferentiableAt ℝ (quotientCoefficient b D N j) e := by
  unfold quotientCoefficient
  simp only [PowerSeries.coeff_mul,Polynomial.coeff_coe]
  apply DifferentiableAt.fun_sum
  intro i hi
  apply (numerator_coefficient_derivative N e i.1).differentiableAt.mul
  simpa only [affineDenominator,Function.comp_apply] using
    (inverse_coefficient_differentiable (b+D e) he i.2).comp e (D.differentiableAt.const_add b)

theorem quotient_series_identity {m a q n : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (e : Coordinates m a) (he : (affineDenominator b D e).coeff 0≠0) :
    (affineDenominator b D e : PowerSeries ℝ)*PowerSeries.mk (fun j=>quotientCoefficient b D N j e)=
      (strongNumerator N e : PowerSeries ℝ) := by
  have hmk:PowerSeries.mk (fun j=>quotientCoefficient b D N j e)=
      (strongNumerator N e : PowerSeries ℝ)*(affineDenominator b D e : PowerSeries ℝ)⁻¹:=by
    ext j
    simp only [PowerSeries.coeff_mk,quotientCoefficient]
  rw [hmk]
  calc _=(strongNumerator N e : PowerSeries ℝ)*((affineDenominator b D e : PowerSeries ℝ)*
           (affineDenominator b D e : PowerSeries ℝ)⁻¹):=by ring
       _=_:=by rw [PowerSeries.mul_inv_cancel _ (by simpa only [Polynomial.constantCoeff_coe] using he),mul_one]

theorem differentiated_quotient_identity {m a q n : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (e v : Coordinates m a) (he : (affineDenominator b D e).coeff 0≠0) :
    (affineDenominator b D e : PowerSeries ℝ)*
        PowerSeries.mk (fun j=>fderiv ℝ (quotientCoefficient b D N j) e v)+
      (parameterPolynomial (D v) : PowerSeries ℝ)*PowerSeries.mk (fun j=>quotientCoefficient b D N j e)=
      (strongNumerator N v : PowerSeries ℝ) := by
  ext j
  have hn:∀ᶠx in 𝓝 e,(affineDenominator b D x).coeff 0≠0:=
    (denominator_coefficient_derivative b D e 0).continuousAt.eventually_ne he
  have heq:(fun x : Coordinates m a=>∑i∈Finset.antidiagonal j,
      (affineDenominator b D x).coeff i.1*quotientCoefficient b D N i.2 x)=ᶠ[𝓝 e]
      fun x=>(strongNumerator N x).coeff j:=by
    filter_upwards [hn] with x hx
    have hc:=congrArg (PowerSeries.coeff j) (quotient_series_identity b D N x hx)
    simpa only [PowerSeries.coeff_mul,Polynomial.coeff_coe,PowerSeries.coeff_mk] using hc
  have hd:=HasFDerivAt.fun_sum (u:=Finset.antidiagonal j) (fun i _=>
    (denominator_coefficient_derivative b D e i.1).mul
      (quotient_coefficient_differentiable b D N e he i.2).hasFDerivAt)
  have hz:=congrArg (fun L : Coordinates m a →L[ℝ] ℝ=>L v)
    (hd.unique ((numerator_coefficient_derivative N e j).congr_of_eventuallyEq heq))
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',
    smul_eq_mul] at hz
  simp only [map_add,PowerSeries.coeff_mul,Polynomial.coeff_coe,PowerSeries.coeff_mk]
  rw [←Finset.sum_add_distrib]
  simpa only [affineDenominator,strongNumerator,parameter_coefficient,
    mul_comm,add_comm] using hz

theorem quotient_derivative_formula {m a q n : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (e v : Coordinates m a) (he : (affineDenominator b D e).coeff 0≠0) :
    PowerSeries.mk (fun j=>fderiv ℝ (quotientCoefficient b D N j) e v)=
      (strongNumerator N v : PowerSeries ℝ)*(affineDenominator b D e : PowerSeries ℝ)⁻¹-
      (strongNumerator N e : PowerSeries ℝ)*((affineDenominator b D e : PowerSeries ℝ)⁻¹)^2*
        (parameterPolynomial (D v) : PowerSeries ℝ) := by
  have hd:=differentiated_quotient_identity b D N e v he
  have heq:(affineDenominator b D e : PowerSeries ℝ)*
      PowerSeries.mk (fun j=>fderiv ℝ (quotientCoefficient b D N j) e v)=
      (strongNumerator N v : PowerSeries ℝ)-(parameterPolynomial (D v) : PowerSeries ℝ)*
        PowerSeries.mk (fun j=>quotientCoefficient b D N j e):=by linear_combination hd
  rw [Paper002.inverse_forcing_unique _ _ _ (by simpa only [Polynomial.constantCoeff_coe] using he) heq]
  have hmk:PowerSeries.mk (fun j=>quotientCoefficient b D N j e)=
      (strongNumerator N e : PowerSeries ℝ)*(affineDenominator b D e : PowerSeries ℝ)⁻¹:=by
    ext j
    simp only [PowerSeries.coeff_mk,quotientCoefficient]
  rw [hmk]
  ring

theorem parameter_coefficient_norm_bound {q : ℕ} (x : EuclideanSpace ℝ (Fin q)) (j : ℕ) :
    |(parameterPolynomial x).coeff j|≤‖x‖ := by
  by_cases hj:j<q
  · rw [parameterPolynomial,Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
    exact PiLp.norm_apply_le x ⟨j,hj⟩
  · rw [parameterPolynomial,Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj),abs_zero]
    exact norm_nonneg _

theorem parameter_support {q : ℕ} (x : EuclideanSpace ℝ (Fin q)) (j : ℕ) (hj : q≤j) :
    (parameterPolynomial x).coeff j=0 := by
  exact Polynomial.ofFn_coeff_eq_zero_of_ge _ hj

theorem quotient_derivative_bound_from_inverse {m a q n : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (e v : Coordinates m a) (he : (affineDenominator b D e).coeff 0≠0)
    (U V ρ : ℝ) (hU : 0≤U) (hV : 0≤V) (hρ : 0<ρ)
    (hInv : ∀j,|PowerSeries.coeff j (affineDenominator b D e : PowerSeries ℝ)⁻¹|≤U*ρ^j)
    (hInv2 : ∀j,|PowerSeries.coeff j (((affineDenominator b D e : PowerSeries ℝ)⁻¹)^2)|≤V*ρ^j)
    (hβ : ‖e.1‖≤1) (j : ℕ) :
    |fderiv ℝ (quotientCoefficient b D N j) e v|≤
      (U*‖N‖*(∑i∈Finset.range n,(ρ⁻¹)^i)+
        V*‖D‖*‖N‖*(∑i∈Finset.range q,(ρ⁻¹)^i)*(∑i∈Finset.range n,(ρ⁻¹)^i))*
      ρ^j*(‖v.1‖+‖e.1‖*‖v.2‖) := by
  let Sn:=∑i∈Finset.range n,(ρ⁻¹)^i
  let Sq:=∑i∈Finset.range q,(ρ⁻¹)^i
  have hSn:0≤Sn:=Finset.sum_nonneg (fun i _=>pow_nonneg (inv_nonneg.mpr hρ.le) i)
  have hSq:0≤Sq:=Finset.sum_nonneg (fun i _=>pow_nonneg (inv_nonneg.mpr hρ.le) i)
  have hN (x : EuclideanSpace ℝ (Fin m)) (k : ℕ):|(parameterPolynomial (N x)).coeff k|≤‖N‖*‖x‖:=
    (parameter_coefficient_norm_bound (N x) k).trans (N.le_opNorm x)
  have hD (k : ℕ):|(parameterPolynomial (D v)).coeff k|≤‖D‖*‖v‖:=
    (parameter_coefficient_norm_bound (D v) k).trans (D.le_opNorm v)
  have hfirst:=Paper002.finite_polynomial_product_bound (strongNumerator N v)
    ((affineDenominator b D e : PowerSeries ℝ)⁻¹) n U ρ (‖N‖*‖v.1‖) hU hρ hInv
    (parameter_support _) (hN v.1) j
  have hinner (k : ℕ):|PowerSeries.coeff k ((parameterPolynomial (D v) : PowerSeries ℝ)*
      ((affineDenominator b D e : PowerSeries ℝ)⁻¹)^2)|≤(V*(‖D‖*‖v‖)*Sq)*ρ^k:=
    Paper002.finite_polynomial_product_bound _ _ q V ρ (‖D‖*‖v‖) hV hρ hInv2
      (parameter_support _) hD k
  have hsecond:=Paper002.finite_polynomial_product_bound (strongNumerator N e)
    ((parameterPolynomial (D v) : PowerSeries ℝ)*((affineDenominator b D e : PowerSeries ℝ)⁻¹)^2)
    n (V*(‖D‖*‖v‖)*Sq) ρ (‖N‖*‖e.1‖) (by positivity) hρ hinner
    (parameter_support _) (hN e.1) j
  have hformula:=congrArg (PowerSeries.coeff j) (quotient_derivative_formula b D N e v he)
  simp only [PowerSeries.coeff_mk,map_sub] at hformula
  have hprod:(strongNumerator N e : PowerSeries ℝ)*((affineDenominator b D e : PowerSeries ℝ)⁻¹)^2*
      (parameterPolynomial (D v) : PowerSeries ℝ)=
      (strongNumerator N e : PowerSeries ℝ)*((parameterPolynomial (D v) : PowerSeries ℝ)*
        ((affineDenominator b D e : PowerSeries ℝ)⁻¹)^2):=by ring
  rw [hprod] at hformula
  have hnorm:‖v‖≤‖v.1‖+‖v.2‖:=by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hweighted:‖e.1‖*‖v‖≤‖v.1‖+‖e.1‖*‖v.2‖:=by
    have hh:=mul_le_mul_of_nonneg_left hnorm (norm_nonneg e.1)
    nlinarith [mul_le_mul_of_nonneg_right hβ (norm_nonneg v.1)]
  rw [hformula]
  calc _≤|PowerSeries.coeff j ((strongNumerator N v : PowerSeries ℝ)*(affineDenominator b D e : PowerSeries ℝ)⁻¹)|+
         |PowerSeries.coeff j ((strongNumerator N e : PowerSeries ℝ)*((parameterPolynomial (D v) : PowerSeries ℝ)*
           ((affineDenominator b D e : PowerSeries ℝ)⁻¹)^2))|:=abs_sub _ _
       _≤U*(‖N‖*‖v.1‖)*Sn*ρ^j+(V*(‖D‖*‖v‖)*Sq)*(‖N‖*‖e.1‖)*Sn*ρ^j:=add_le_add hfirst hsecond
       _=(U*‖N‖*Sn*ρ^j)*‖v.1‖+(V*‖D‖*‖N‖*Sq*Sn*ρ^j)*(‖e.1‖*‖v‖):=by ring
       _≤(U*‖N‖*Sn*ρ^j)*(‖v.1‖+‖e.1‖*‖v.2‖)+
           (V*‖D‖*‖N‖*Sq*Sn*ρ^j)*(‖v.1‖+‖e.1‖*‖v.2‖):=by
         exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
           (mul_le_mul_of_nonneg_left hweighted (by positivity))
       _=_:=by dsimp only [Sn,Sq];ring

theorem affine_inverse_uniform {m a q : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (hmin : ∀z : ℂ,‖z‖≤1→((parameterPolynomial b).map Complex.ofRealHom).eval z≠0) :
    ∃δ U V ρ : ℝ,0<δ ∧ 0≤U ∧ 0≤V ∧ 0<ρ ∧ ρ<1 ∧
      ∀e : Coordinates m a,‖e‖≤δ→
        (affineDenominator b D e).coeff 0≠0 ∧
        (∀j,|PowerSeries.coeff j (affineDenominator b D e : PowerSeries ℝ)⁻¹|≤U*ρ^j) ∧
        (∀j,|PowerSeries.coeff j (((affineDenominator b D e : PowerSeries ℝ)⁻¹)^2)|≤V*ρ^j) := by
  obtain ⟨δ0,U,ρ0,hδ0,hU,hρ0,hρ01,happly⟩:=Paper002.fir_uniform_inverse_exponential (WithLp.ofLp b) hmin
  let δ:=min 1 (δ0/(‖D‖+1))
  let ρ:=(ρ0+1)/2
  have hδ:0<δ:=lt_min (by norm_num) (div_pos hδ0 (by positivity))
  have hρ:0<ρ:=by dsimp only [ρ];linarith
  have hρ0ρ:ρ0<ρ:=by dsimp only [ρ];linarith
  have hρ1:ρ<1:=by dsimp only [ρ];linarith
  obtain ⟨M,hM,hdecay⟩:=Paper002.polynomial_prefactor_decay ρ0 ρ hρ0.le hρ hρ0ρ
  refine ⟨δ,U,U^2*M,ρ,hδ,hU,by positivity,hρ,hρ1,?_⟩
  intro e he
  have hclose:‖WithLp.toLp 2 (WithLp.ofLp (b+D e)-WithLp.ofLp b)‖≤δ0:=by
    change ‖(b+D e)-b‖≤δ0
    rw [add_sub_cancel_left]
    have h1:‖D e‖≤‖D‖*δ:=(D.le_opNorm e).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
    have h2:δ≤δ0/(‖D‖+1):=min_le_right _ _
    have h3:δ*(‖D‖+1)≤δ0:=(le_div_iff₀ (by positivity)).mp h2
    nlinarith
  have hi:=happly (WithLp.ofLp (b+D e)) hclose
  have hzero:(affineDenominator b D e).coeff 0≠0:=by
    simpa only [affineDenominator,parameterPolynomial,Polynomial.constantCoeff_coe] using hi.1
  have hcoeff (j : ℕ):|PowerSeries.coeff j (affineDenominator b D e : PowerSeries ℝ)⁻¹|≤U*ρ0^j:=hi.2 j
  refine ⟨hzero,fun j=>(hcoeff j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le hρ0ρ.le j) hU),?_⟩
  intro j
  have hh:=Paper002.power_series_product_exponential
    ((affineDenominator b D e : PowerSeries ℝ)⁻¹) ((affineDenominator b D e : PowerSeries ℝ)⁻¹)
    U U ρ0 hU hU hρ0.le hcoeff hcoeff j
  rw [←pow_two] at hh
  have hd:=mul_le_mul_of_nonneg_left (hdecay j) (sq_nonneg U)
  nlinarith

theorem uniform_quotient_derivative {m a q n : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (N : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hmin : ∀z : ℂ,‖z‖≤1→((parameterPolynomial b).map Complex.ofRealHom).eval z≠0) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧
      ∀e : Coordinates m a,‖e‖≤δ→∀v : Coordinates m a,∀j : ℕ,
        |fderiv ℝ (quotientCoefficient b D N j) e v|≤C*ρ^j*(‖v.1‖+‖e.1‖*‖v.2‖) := by
  obtain ⟨δ0,U,V,ρ,hδ0,hU,hV,hρ,hρ1,happly⟩:=affine_inverse_uniform b D hmin
  let C:=U*‖N‖*(∑i∈Finset.range n,(ρ⁻¹)^i)+
    V*‖D‖*‖N‖*(∑i∈Finset.range q,(ρ⁻¹)^i)*(∑i∈Finset.range n,(ρ⁻¹)^i)
  have hC:0≤C:=by dsimp only [C];positivity
  refine ⟨min δ0 1,C,ρ,lt_min hδ0 (by norm_num),hC,hρ,hρ1,?_⟩
  intro e he v j
  have hh:=happly e (he.trans (min_le_left _ _))
  have hβ:‖e.1‖≤1:=(norm_fst_le e).trans (he.trans (min_le_right _ _))
  exact quotient_derivative_bound_from_inverse b D N e v hh.1 U V ρ hU hV hρ hh.2.1 hh.2.2 hβ j

end GramCov.FrozenDerivative
