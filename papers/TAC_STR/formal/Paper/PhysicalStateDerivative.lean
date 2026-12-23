import Paper.PhysicalResponse
import Paper.PhysicalTransfer
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GramCov.FrozenDerivative
open Matrix Polynomial PowerSeries Real Paper002.Moment SourceWeak
open scoped BigOperators Topology

noncomputable def physicalNoiseSeries (p q : ℕ) (A B Ah Bh : ℝ[X]) : Fin (p+q)→PowerSeries ℝ :=
  Fin.append (fun i : Fin p => ((Polynomial.X^i.val : ℝ[X]) : PowerSeries ℝ)*(Bh : PowerSeries ℝ)*
    ((A*Bh-B*(Ah-1) : ℝ[X]) : PowerSeries ℝ)⁻¹)
    (fun i : Fin q=>((Polynomial.X^i.val : ℝ[X]) : PowerSeries ℝ)*((Ah-1 : ℝ[X]) : PowerSeries ℝ)*
      ((A*Bh-B*(Ah-1) : ℝ[X]) : PowerSeries ℝ)⁻¹)

noncomputable def physicalBaseSeries (p q : ℕ) (Ac Bc : ℝ[X]) : Fin (p+q)→PowerSeries ℝ :=
  Fin.append (fun i : Fin p=>((Polynomial.X^i.val : ℝ[X]) : PowerSeries ℝ))
    (fun i : Fin q=>((Polynomial.X^i.val*Ac : ℝ[X]) : PowerSeries ℝ)*(Bc : PowerSeries ℝ)⁻¹)

noncomputable def physicalFilterPolynomials (p q : ℕ) (D Ac Bc : ℝ[X]) : Fin (p+q)→ℝ[X] :=
  Fin.append (fun i : Fin p=>Polynomial.X^i.val*D*Bc)
    (fun i : Fin q=>Polynomial.X^i.val*(1+D*Ac))

theorem physical_noise_series_decomposition (p q : ℕ) (D Ac Bc dA dB : ℝ[X])
    (hH : PowerSeries.constantCoeff (((1+D*Ac)*(D*Bc+dB)-D*Bc*(D*Ac+dA) : ℝ[X]) : PowerSeries ℝ)≠0)
    (hBc : PowerSeries.constantCoeff (Bc : PowerSeries ℝ)≠0) (i : Fin (p+q)) :
    physicalNoiseSeries p q (1+D*Ac) (D*Bc) (1+D*Ac+dA) (D*Bc+dB) i=
      physicalBaseSeries p q Ac Bc i+
      ((physicalFilterPolynomials p q D Ac Bc i : PowerSeries ℝ)*(Bc : PowerSeries ℝ)⁻¹)*
        ((Bc*dA-Ac*dB : ℝ[X]) : PowerSeries ℝ)*
        (((1+D*Ac)*(D*Bc+dB)-D*Bc*(D*Ac+dA) : ℝ[X]) : PowerSeries ℝ)⁻¹ := by
  have hdecomp:=frozen_noise_transfer_decomposition D Ac Bc dA dB hH hBc
  have hinv:=PowerSeries.mul_inv_cancel (Bc : PowerSeries ℝ) hBc
  have hAh:1+D*Ac+dA-1=D*Ac+dA:=by ring
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp only [physicalNoiseSeries,physicalBaseSeries,physicalFilterPolynomials,Fin.append_left,hAh,
      Polynomial.coe_mul]
    rw [mul_assoc, hdecomp.1]
    calc _=((Polynomial.X^j.val : ℝ[X]) : PowerSeries ℝ)+
          ((Polynomial.X^j.val : ℝ[X]) : PowerSeries ℝ)*(D : PowerSeries ℝ)*
          ((Bc*dA-Ac*dB : ℝ[X]) : PowerSeries ℝ)*
          (((1+D*Ac)*(D*Bc+dB)-D*Bc*(D*Ac+dA) : ℝ[X]) : PowerSeries ℝ)⁻¹:=by ring
         _=_:=by
          conv_rhs=>rw [show ((Polynomial.X^j.val : ℝ[X]) : PowerSeries ℝ)*(D : PowerSeries ℝ)*(Bc : PowerSeries ℝ)*
              (Bc : PowerSeries ℝ)⁻¹=((Polynomial.X^j.val : ℝ[X]) : PowerSeries ℝ)*(D : PowerSeries ℝ) by rw [mul_assoc,mul_assoc,hinv,mul_one]]
  · simp only [physicalNoiseSeries,physicalBaseSeries,physicalFilterPolynomials,Fin.append_right,hAh,
      Polynomial.coe_mul]
    rw [mul_assoc,hdecomp.2]
    ring

noncomputable def actualPhysicalNoiseCoefficient (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : RLS.Mat m)
    (j : ℕ) (e : Coordinates m (k+1)) : EuclideanSpace ℝ (Fin (p+q)) :=
  let x:=actualParameterMap p (q+1) m k Ac Bc S W e
  WithLp.toLp 2 (fun i=>PowerSeries.coeff j (physicalNoiseSeries p q (1+D*Ac) (D*Bc)
    (1+D*Ac+outputIncrement p x.1) (D*Bc+Polynomial.ofFn (q+1) x.2) i))

theorem actual_physical_noise_filtered_identity (p q m k : ℕ) (Dcommon Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+Dcommon*Ac-1).natDegree≤p) (hTrueB : (Dcommon*Bc).natDegree<q+1)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : RLS.Mat m) (e : Coordinates m (k+1))
    (he : (affineDenominator (actualBaseCoefficients p (q+1) (Dcommon*Bc))
      (actualDenominatorOperator p (q+1) m k (1+Dcommon*Ac) (Dcommon*Bc) Ac Bc S W) e).coeff 0≠0)
    (hBc : PowerSeries.constantCoeff (Bc : PowerSeries ℝ)≠0) (j : ℕ) :
    actualPhysicalNoiseCoefficient p q m k Dcommon Ac Bc S W j e=
      filteredVectorCoefficient (actualBaseCoefficients p (q+1) (Dcommon*Bc))
        (actualDenominatorOperator p (q+1) m k (1+Dcommon*Ac) (Dcommon*Bc) Ac Bc S W)
        (actualNumeratorOperator m W) (physicalBaseSeries p q Ac Bc)
        (fun i=>(physicalFilterPolynomials p q Dcommon Ac Bc i : PowerSeries ℝ)*(Bc : PowerSeries ℝ)⁻¹) j e := by
  let x:=actualParameterMap p (q+1) m k Ac Bc S W e
  let Ah:=1+Dcommon*Ac+outputIncrement p x.1
  let Bh:=Dcommon*Bc+Polynomial.ofFn (q+1) x.2
  let H:=(1+Dcommon*Ac)*Bh-Dcommon*Bc*(Ah-1)
  have hden:=actual_annihilator_polynomial_affine p (q+1) (1+Dcommon*Ac) (Dcommon*Bc)
    hTrueA hTrueB (actualParameterMap p (q+1) m k Ac Bc S W) e
  have hH:H.coeff 0≠0:=by
    change ((1+Dcommon*Ac)*(Dcommon*Bc+Polynomial.ofFn (q+1) (actualParameterMap p (q+1) m k Ac Bc S W e).2)-
      Dcommon*Bc*(1+Dcommon*Ac+outputIncrement p (actualParameterMap p (q+1) m k Ac Bc S W e).1-1)).coeff 0≠0
    rw [←hden]
    exact he
  have hQ:PowerSeries.mk (fun l=>quotientCoefficient (actualBaseCoefficients p (q+1) (Dcommon*Bc))
      (actualDenominatorOperator p (q+1) m k (1+Dcommon*Ac) (Dcommon*Bc) Ac Bc S W)
      (actualNumeratorOperator m W) l e)=
      (physicalNumerator Ac Bc Ah Bh : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹:=by
    ext l
    rw [PowerSeries.coeff_mk,←actual_weak_quotient_identity p (q+1) m k Dcommon Ac Bc hAc hA hB hsize hTrueA hTrueB S hS W l e]
    rfl
  have hn:physicalNumerator Ac Bc Ah Bh=Bc*outputIncrement p x.1-Ac*Polynomial.ofFn (q+1) x.2:=
    physical_numerator_increments Dcommon Ac Bc (outputIncrement p x.1) (Polynomial.ofFn (q+1) x.2)
  have hAh:Ah-1=Dcommon*Ac+outputIncrement p x.1:=by dsimp only [Ah];ring
  have hHs:PowerSeries.constantCoeff (((1+Dcommon*Ac)*(Dcommon*Bc+Polynomial.ofFn (q+1) x.2)-Dcommon*Bc*(Dcommon*Ac+outputIncrement p x.1) : ℝ[X]) : PowerSeries ℝ)≠0:=by
    simpa only [H,Ah,Bh,hAh,Polynomial.constantCoeff_coe] using hH
  ext i
  change PowerSeries.coeff j (physicalNoiseSeries p q (1+Dcommon*Ac) (Dcommon*Bc) Ah Bh i)=_
  rw [physical_noise_series_decomposition p q Dcommon Ac Bc (outputIncrement p x.1) (Polynomial.ofFn (q+1) x.2) hHs hBc i]
  simp only [filteredVectorCoefficient,filteredCoefficient,PiLp.toLp_apply,←map_add,hQ,hn]
  congr 1
  dsimp only [H]
  rw [hAh]
  ring

theorem actual_uniform_physical_noise_derivative (p q m k : ℕ) (Dcommon Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+Dcommon*Ac-1).natDegree≤p) (hTrueB : (Dcommon*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((Dcommon*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : RLS.Mat m) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧
      ∀e : Coordinates m (k+1),‖e‖≤δ→∀v : Coordinates m (k+1),∀j : ℕ,
      DifferentiableAt ℝ (actualPhysicalNoiseCoefficient p q m k Dcommon Ac Bc S W j) e ∧
      ‖fderiv ℝ (actualPhysicalNoiseCoefficient p q m k Dcommon Ac Bc S W j) e v‖≤
        C*ρ^j*(‖v.1‖+‖e.1‖*‖v.2‖) := by
  let b:=actualBaseCoefficients p (q+1) (Dcommon*Bc)
  let D:=actualDenominatorOperator p (q+1) m k (1+Dcommon*Ac) (Dcommon*Bc) Ac Bc S W
  let N:=actualNumeratorOperator m W
  let G0:=physicalBaseSeries p q Ac Bc
  let G:=fun i : Fin (p+q)=>(physicalFilterPolynomials p q Dcommon Ac Bc i : PowerSeries ℝ)*(Bc : PowerSeries ℝ)⁻¹
  have hb:parameterPolynomial b=Dcommon*Bc:=by
    exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (show (Dcommon*Bc).natDegree<p+(q+1)-1+1 by omega)
  have hbase:∀z : ℂ,‖z‖≤1→((parameterPolynomial b).map Complex.ofRealHom).eval z≠0:=by
    simpa only [hb] using hmin
  have hminBc:∀z : ℂ,‖z‖≤1→(Bc.map Complex.ofRealHom).eval z≠0:=by
    intro z hz
    have hh:=hmin z hz
    simp only [Polynomial.map_mul,Polynomial.eval_mul] at hh
    exact (mul_ne_zero_iff.mp hh).2
  have hBc:PowerSeries.constantCoeff (Bc : PowerSeries ℝ)≠0:=by
    have hh:=hminBc 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero] using hh
  obtain ⟨U0,σ0,hU0,hσ0,hσ01,hG0⟩:=Paper002.minimum_phase_real_inverse_exponential Bc hminBc
  let σ:=(σ0+1)/2
  have hσ:0<σ:=by dsimp only [σ];linarith
  have hσ1:σ<1:=by dsimp only [σ];linarith
  have hσ0σ:σ0<σ:=by dsimp only [σ];linarith
  obtain ⟨U,hU,hG⟩:=finite_polynomial_filter_bound (physicalFilterPolynomials p q Dcommon Ac Bc)
    (Bc : PowerSeries ℝ)⁻¹ U0 σ0 σ hU0 hσ0 hσ hσ0σ hG0
  obtain ⟨δ0,C,ρ,hδ0,hC,hρ,hρ1,hbound⟩:=uniform_filtered_vector_derivative b D N hbase G0 G U σ hU hσ hσ1 hG
  obtain ⟨δ1,U1,V1,ρ1,hδ1,hU1,hV1,hρb,hρb1,hinv⟩:=affine_inverse_uniform b D hbase
  refine ⟨min δ0 δ1,C,ρ,lt_min hδ0 hδ1,hC,hρ,hρ1,?_⟩
  intro e he v j
  have he0:‖e‖≤δ0:=he.trans (min_le_left _ _)
  have he1:‖e‖≤δ1:=he.trans (min_le_right _ _)
  have hz:=(hinv e he1).1
  have hn:∀ᶠx in 𝓝 e,(affineDenominator b D x).coeff 0≠0:=
    (denominator_coefficient_derivative b D e 0).continuousAt.eventually_ne hz
  have heq:actualPhysicalNoiseCoefficient p q m k Dcommon Ac Bc S W j=ᶠ[𝓝 e]
      filteredVectorCoefficient b D N G0 G j:=by
    filter_upwards [hn] with x hx
    exact actual_physical_noise_filtered_identity p q m k Dcommon Ac Bc hAc hA hB hsize
      hTrueA hTrueB S hS W x hx hBc j
  constructor
  · exact ((hbound e he0 v j).1).congr_of_eventuallyEq heq
  · rw [heq.fderiv_eq]
    exact (hbound e he0 v j).2

theorem actual_physical_current_impulse (p q m k : ℕ) (Dcommon Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+Dcommon*Ac-1).natDegree≤p) (hTrueB : (Dcommon*Bc).natDegree<q+1)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : RLS.Mat m) (e : Coordinates m (k+1))
    (he : (affineDenominator (actualBaseCoefficients p (q+1) (Dcommon*Bc))
      (actualDenominatorOperator p (q+1) m k (1+Dcommon*Ac) (Dcommon*Bc) Ac Bc S W) e).coeff 0≠0)
    (hBc : PowerSeries.constantCoeff (Bc : PowerSeries ℝ)≠0) :
    actualPhysicalNoiseCoefficient p q m k Dcommon Ac Bc S W 0 e=
      WithLp.toLp 2 (fun i=>PowerSeries.coeff 0 (physicalBaseSeries p q Ac Bc i)) := by
  rw [actual_physical_noise_filtered_identity p q m k Dcommon Ac Bc hAc hA hB hsize
    hTrueA hTrueB S hS W e he hBc 0]
  have hzero:quotientCoefficient (actualBaseCoefficients p (q+1) (Dcommon*Bc))
      (actualDenominatorOperator p (q+1) m k (1+Dcommon*Ac) (Dcommon*Bc) Ac Bc S W)
      (actualNumeratorOperator m W) 0 e=0:=by
    unfold quotientCoefficient strongNumerator
    rw [actual_numerator_operator_polynomial]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff,map_mul,Polynomial.constantCoeff_coe,
      Polynomial.mul_coeff_zero,Polynomial.coeff_X_zero,zero_mul]
  ext i
  simp only [filteredVectorCoefficient,PiLp.toLp_apply,filteredCoefficient,
    PowerSeries.coeff_mul,Finset.Nat.antidiagonal_zero,Finset.sum_singleton,
    PowerSeries.coeff_mk,hzero,mul_zero,add_zero]

end GramCov.FrozenDerivative
