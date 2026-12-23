import Paper.PhysicalResponse
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GramCov.FrozenDerivative
open Matrix Polynomial PowerSeries Real Paper002.Moment
open scoped BigOperators Topology

noncomputable def affineInverseCoefficient {m a q : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q)) (j : ℕ) (e : Coordinates m a) : ℝ :=
  PowerSeries.coeff j (affineDenominator b D e : PowerSeries ℝ)⁻¹

theorem affine_inverse_differentiable {m a q : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q)) (j : ℕ) (e : Coordinates m a)
    (he : (affineDenominator b D e).coeff 0≠0) :
    DifferentiableAt ℝ (affineInverseCoefficient b D j) e := by
  simpa only [affineInverseCoefficient,affineDenominator,Function.comp_apply] using
    (inverse_coefficient_differentiable (b+D e) he j).comp e (D.differentiableAt.const_add b)

theorem affine_inverse_derivative_formula {m a q : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q)) (e v : Coordinates m a)
    (he : (affineDenominator b D e).coeff 0≠0) :
    PowerSeries.mk (fun j=>fderiv ℝ (affineInverseCoefficient b D j) e v)=
      -((affineDenominator b D e : PowerSeries ℝ)⁻¹)^2*(parameterPolynomial (D v) : PowerSeries ℝ) := by
  have hn:∀ᶠx in 𝓝 e,(affineDenominator b D x).coeff 0≠0:=
    (denominator_coefficient_derivative b D e 0).continuousAt.eventually_ne he
  have hd:(affineDenominator b D e : PowerSeries ℝ)*
      PowerSeries.mk (fun j=>fderiv ℝ (affineInverseCoefficient b D j) e v)+
      (parameterPolynomial (D v) : PowerSeries ℝ)*(affineDenominator b D e : PowerSeries ℝ)⁻¹=0:=by
    ext j
    have heq:(fun x : Coordinates m a=>∑i∈Finset.antidiagonal j,
        (affineDenominator b D x).coeff i.1*affineInverseCoefficient b D i.2 x)=ᶠ[𝓝 e]
        fun _=>PowerSeries.coeff j (1 : PowerSeries ℝ):=by
      filter_upwards [hn] with x hx
      have hh:=congrArg (PowerSeries.coeff j) (PowerSeries.mul_inv_cancel
        (affineDenominator b D x : PowerSeries ℝ) (by simpa only [Polynomial.constantCoeff_coe] using hx))
      simpa only [PowerSeries.coeff_mul,Polynomial.coeff_coe,affineInverseCoefficient] using hh
    have hf:=HasFDerivAt.fun_sum (u:=Finset.antidiagonal j) (fun i _=>
      (denominator_coefficient_derivative b D e i.1).mul (affine_inverse_differentiable b D i.2 e he).hasFDerivAt)
    have hh:=congrArg (fun L : Coordinates m a →L[ℝ] ℝ=>L v)
      (hf.unique ((hasFDerivAt_const (PowerSeries.coeff j (1 : PowerSeries ℝ)) e).congr_of_eventuallyEq heq))
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,
      ContinuousLinearMap.zero_apply] at hh
    simp only [map_add,PowerSeries.coeff_mul,Polynomial.coeff_coe,PowerSeries.coeff_mk,map_zero]
    rw [←Finset.sum_add_distrib]
    simpa only [affineDenominator,parameter_coefficient,affineInverseCoefficient,mul_comm,add_comm] using hh
  have heq:(affineDenominator b D e : PowerSeries ℝ)*PowerSeries.mk (fun j=>fderiv ℝ (affineInverseCoefficient b D j) e v)=
      -(parameterPolynomial (D v) : PowerSeries ℝ)*(affineDenominator b D e : PowerSeries ℝ)⁻¹:=by
    linear_combination hd
  rw [Paper002.inverse_forcing_unique _ _ _ (by simpa only [Polynomial.constantCoeff_coe] using he) heq]
  ring

noncomputable def referenceCoefficient {m a q : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (P : ℝ[X]) (j : ℕ) (e : Coordinates m a) : ℝ :=
  PowerSeries.coeff j ((P : PowerSeries ℝ)*(affineDenominator b D e : PowerSeries ℝ)⁻¹)

theorem reference_coefficient_differentiable {m a q : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q)) (P : ℝ[X]) (j : ℕ)
    (e : Coordinates m a) (he : (affineDenominator b D e).coeff 0≠0) :
    DifferentiableAt ℝ (referenceCoefficient b D P j) e := by
  unfold referenceCoefficient
  simp only [PowerSeries.coeff_mul,Polynomial.coeff_coe]
  exact DifferentiableAt.fun_sum (fun i hi=>(affine_inverse_differentiable b D i.2 e he).const_mul _)

theorem reference_coefficient_derivative {m a q : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q)) (P : ℝ[X]) (j : ℕ)
    (e v : Coordinates m a) (he : (affineDenominator b D e).coeff 0≠0) :
    fderiv ℝ (referenceCoefficient b D P j) e v=
      PowerSeries.coeff j (-(P : PowerSeries ℝ)*((affineDenominator b D e : PowerSeries ℝ)⁻¹)^2*
        (parameterPolynomial (D v) : PowerSeries ℝ)) := by
  have hd:=HasFDerivAt.fun_sum (u:=Finset.antidiagonal j) (fun i _=>
    (affine_inverse_differentiable b D i.2 e he).hasFDerivAt.const_mul (P.coeff i.1))
  have hfun:referenceCoefficient b D P j=fun x=>∑i∈Finset.antidiagonal j,P.coeff i.1*affineInverseCoefficient b D i.2 x:=by
    funext x
    simp only [referenceCoefficient,PowerSeries.coeff_mul,Polynomial.coeff_coe,affineInverseCoefficient]
  have hh:fderiv ℝ (referenceCoefficient b D P j) e v=
      PowerSeries.coeff j ((P : PowerSeries ℝ)*PowerSeries.mk (fun l=>fderiv ℝ (affineInverseCoefficient b D l) e v)):=by
    rw [hfun,hd.fderiv]
    simp only [PowerSeries.coeff_mul,Polynomial.coeff_coe,PowerSeries.coeff_mk,
      ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [hh,affine_inverse_derivative_formula b D e v he]
  congr 1
  ring

theorem reference_derivative_bound {m a q : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q)) (P : ℝ[X])
    (e v : Coordinates m a) (he : (affineDenominator b D e).coeff 0≠0)
    (U V M ρ σ : ℝ) (hU : 0≤U) (hV : 0≤V) (hM : 0≤M)
    (hρ : 0≤ρ) (hσ : 0<σ)
    (hP : ∀j,|PowerSeries.coeff j (P : PowerSeries ℝ)|≤U*ρ^j)
    (hInv : ∀j,|PowerSeries.coeff j (((affineDenominator b D e : PowerSeries ℝ)⁻¹)^2)|≤V*ρ^j)
    (hMb : ∀j : ℕ,(j+1)*ρ^j≤M*σ^j) (j : ℕ) :
    |fderiv ℝ (referenceCoefficient b D P j) e v|≤
      (U*V*M*‖D‖*(∑i∈Finset.range q,(σ⁻¹)^i))*σ^j*‖v‖ := by
  let R:=(P : PowerSeries ℝ)*((affineDenominator b D e : PowerSeries ℝ)⁻¹)^2
  have hR (k : ℕ):|PowerSeries.coeff k R|≤U*V*M*σ^k:=by
    have hh:=Paper002.power_series_product_exponential (P : PowerSeries ℝ)
      (((affineDenominator b D e : PowerSeries ℝ)⁻¹)^2) U V ρ hU hV hρ hP hInv k
    have hm:=mul_le_mul_of_nonneg_right (hMb k) (mul_nonneg hU hV)
    exact hh.trans (by nlinarith only [hm])
  have hD (k : ℕ):|(parameterPolynomial (D v)).coeff k|≤‖D‖*‖v‖:=
    (parameter_coefficient_norm_bound (D v) k).trans (D.le_opNorm v)
  have hh:=Paper002.finite_polynomial_product_bound (parameterPolynomial (D v)) R q
    (U*V*M) σ (‖D‖*‖v‖) (by positivity) hσ hR (parameter_support (D v)) hD j
  rw [reference_coefficient_derivative b D P j e v he]
  have hex:-(P : PowerSeries ℝ)*((affineDenominator b D e : PowerSeries ℝ)⁻¹)^2*
      (parameterPolynomial (D v) : PowerSeries ℝ)=-((parameterPolynomial (D v) : PowerSeries ℝ)*R):=by dsimp only [R];ring
  rw [hex,map_neg,abs_neg]
  exact hh.trans_eq (by ring)

theorem finite_vector_derivative_coordinate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (f : Fin d→E→ℝ) (e v : E) (hf : ∀i,DifferentiableAt ℝ (f i) e) (i : Fin d) :
    (fderiv ℝ (fun x=>WithLp.toLp 2 (fun k=>f k x) : E→EuclideanSpace ℝ (Fin d)) e v) i=
      fderiv ℝ (f i) e v := by
  have hd:DifferentiableAt ℝ (fun x=>WithLp.toLp 2 (fun k=>f k x) : E→EuclideanSpace ℝ (Fin d)) e:=
    (differentiableAt_piLp 2).2 hf
  have hc:HasFDerivAt (f i) ((PiLp.proj 2 (fun _ : Fin d=>ℝ) i).comp
      (fderiv ℝ (fun x=>WithLp.toLp 2 (fun k=>f k x) : E→EuclideanSpace ℝ (Fin d)) e)) e:=by
    simpa only [Function.comp_apply,PiLp.toLp_apply] using
      (PiLp.hasFDerivAt_apply 2 (WithLp.toLp 2 (fun k=>f k e)) i).comp e hd.hasFDerivAt
  exact congrArg (fun L=>L v) (hc.unique (hf i).hasFDerivAt)

noncomputable def referenceVectorCoefficient {d m a q : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q))
    (P : Fin d→ℝ[X]) (j : ℕ) (e : Coordinates m a) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i=>referenceCoefficient b D (P i) j e)

theorem uniform_reference_vector_derivative {d m a q : ℕ} (b : EuclideanSpace ℝ (Fin q))
    (D : Coordinates m a →L[ℝ] EuclideanSpace ℝ (Fin q)) (P : Fin d→ℝ[X])
    (hmin : ∀z : ℂ,‖z‖≤1→((parameterPolynomial b).map Complex.ofRealHom).eval z≠0) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧
      ∀e : Coordinates m a,‖e‖≤δ→∀v : Coordinates m a,∀j : ℕ,
      DifferentiableAt ℝ (referenceVectorCoefficient b D P j) e ∧
      ‖fderiv ℝ (referenceVectorCoefficient b D P j) e v‖≤C*ρ^j*‖v‖ := by
  obtain ⟨δ,U0,V,ρ0,hδ,hU0,hV,hρ0,hρ01,hinv⟩:=affine_inverse_uniform b D hmin
  have hp:∀i : Fin d,∃C : ℝ,0≤C ∧ ∀j,|PowerSeries.coeff j (P i : PowerSeries ℝ)|≤C*ρ0^j:=
    fun i=>Paper002.polynomial_exponential_bound (P i) ρ0 hρ0
  choose Cp hCp hcoeff using hp
  let U:=∑i,Cp i
  have hU:0≤U:=Finset.sum_nonneg (fun i hi=>hCp i)
  have hP (i : Fin d) (j : ℕ):|PowerSeries.coeff j (P i : PowerSeries ℝ)|≤U*ρ0^j:=
    (hcoeff i j).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun k hk=>hCp k) (Finset.mem_univ i)) (pow_nonneg hρ0.le j))
  let ρ:=(ρ0+1)/2
  have hρ:0<ρ:=by dsimp only [ρ];linarith
  have hρ0ρ:ρ0<ρ:=by dsimp only [ρ];linarith
  have hρ1:ρ<1:=by dsimp only [ρ];linarith
  obtain ⟨M,hM,hMb⟩:=Paper002.polynomial_prefactor_decay ρ0 ρ hρ0.le hρ hρ0ρ
  let C0:=U*V*M*‖D‖*(∑i∈Finset.range q,(ρ⁻¹)^i)
  have hC0:0≤C0:=by dsimp only [C0];positivity
  refine ⟨δ,(d+1:ℝ)*C0,ρ,hδ,by positivity,hρ,hρ1,?_⟩
  intro e he v j
  have hz:=(hinv e he).1
  have hd (i : Fin d):DifferentiableAt ℝ (referenceCoefficient b D (P i) j) e:=
    reference_coefficient_differentiable b D (P i) j e hz
  constructor
  · exact (differentiableAt_piLp 2).2 hd
  · have hh:=finite_coordinate_norm_bound (fderiv ℝ (referenceVectorCoefficient b D P j) e v)
      (C0*ρ^j*‖v‖) (by positivity) (fun i=>by
        rw [show (fderiv ℝ (referenceVectorCoefficient b D P j) e v) i=
          fderiv ℝ (referenceCoefficient b D (P i) j) e v by
            exact finite_vector_derivative_coordinate (fun k=>referenceCoefficient b D (P k) j) e v hd i]
        exact reference_derivative_bound b D (P i) e v hz U V M ρ0 ρ hU hV hM hρ0.le hρ
          (hP i) (hinv e he).2.2 hMb j)
    exact hh.trans_eq (by dsimp only [C0];ring)

end GramCov.FrozenDerivative
