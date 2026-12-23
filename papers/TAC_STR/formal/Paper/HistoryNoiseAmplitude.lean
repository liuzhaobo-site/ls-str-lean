import Paper.FullHistoryDerivative
import Paper.FrozenVariationARX

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem physical_base_vector_exponential (p q : ℕ) (Ac Bc : ℝ[X])
    (hmin : ∀z : ℂ,‖z‖≤1→(Bc.map Complex.ofRealHom).eval z≠0) :
    ∃C ρ : ℝ,0≤C ∧ 0<ρ ∧ ρ<1 ∧ ∀j : ℕ,
      ‖WithLp.toLp 2 (fun i=>PowerSeries.coeff j (physicalBaseSeries p q Ac Bc i))‖≤C*ρ^j := by
  obtain ⟨U,σ,hU,hσ,hσ1,hg⟩:=Paper002.minimum_phase_real_inverse_exponential Bc hmin
  have hBc : PowerSeries.constantCoeff (Bc : PowerSeries ℝ)≠0:=by
    have hz:=hmin 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero] using hz
  let ρ:=(σ+1)/2
  have hρ : 0<ρ:=by dsimp only [ρ];linarith
  have hρ1 : ρ<1:=by dsimp only [ρ];linarith
  have hσρ : σ<ρ:=by dsimp only [ρ];linarith
  let P : Fin (p+q)→ℝ[X]:=Fin.append (fun i : Fin p=>Polynomial.X^i.val*Bc)
    (fun i : Fin q=>Polynomial.X^i.val*Ac)
  obtain ⟨C,hC,hcoeff⟩:=finite_polynomial_filter_bound P (Bc : PowerSeries ℝ)⁻¹ U σ ρ hU hσ hρ hσρ hg
  refine ⟨(((p+q:ℕ):ℝ)+1)*C,ρ,by positivity,hρ,hρ1,?_⟩
  intro j
  have heq (i : Fin (p+q)) : physicalBaseSeries p q Ac Bc i=(P i : PowerSeries ℝ)*(Bc : PowerSeries ℝ)⁻¹:=by
    refine Fin.addCases (fun a=>?_) (fun a=>?_) i
    · simp only [physicalBaseSeries,P,Fin.append_left,Polynomial.coe_mul]
      rw [mul_assoc,PowerSeries.mul_inv_cancel _ hBc,mul_one]
    · simp only [physicalBaseSeries,P,Fin.append_right]
  have hh:=finite_coordinate_norm_bound (WithLp.toLp 2 (fun i=>PowerSeries.coeff j (physicalBaseSeries p q Ac Bc i)))
    (C*ρ^j) (by positivity) (fun i=>by simpa only [PiLp.toLp_apply,heq] using hcoeff i j)
  exact hh.trans_eq (by ring)

theorem actual_history_zero_parameter (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hB : PowerSeries.constantCoeff ((D*Bc : ℝ[X]) : PowerSeries ℝ)≠0)
    (hBc : PowerSeries.constantCoeff (Bc : PowerSeries ℝ)≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m) (j : ℕ) :
    actualHistoryNoiseCoefficient p q m k D Ac Bc S W j 0=
      WithLp.toLp 2 (fun i=>PowerSeries.coeff j (physicalBaseSeries p (q+1) Ac Bc i)) := by
  have hh : PowerSeries.constantCoeff (((1+D*Ac)*(D*Bc+0)-D*Bc*(D*Ac+0) : ℝ[X]) : PowerSeries ℝ)≠0:=by
    have he : (1+D*Ac)*(D*Bc+0)-D*Bc*(D*Ac+0)=D*Bc:=by ring
    rwa [he]
  ext i
  change PowerSeries.coeff j (physicalNoiseSeries p (q+1) (1+D*Ac) (D*Bc)
    (1+D*Ac+outputIncrement p (actualParameterMap p (q+1) m k Ac Bc S W 0).1)
    (D*Bc+Polynomial.ofFn (q+1) (actualParameterMap p (q+1) m k Ac Bc S W 0).2) i)=_
  simp only [map_zero,Prod.fst_zero,Prod.snd_zero,outputIncrement,mul_zero,add_zero]
  have hi:=physical_noise_series_decomposition p (q+1) D Ac Bc 0 0 hh hBc i
  simpa only [mul_zero,sub_self,Polynomial.coe_zero,zero_mul,mul_zero,add_zero] using congrArg (PowerSeries.coeff j) hi

theorem actual_uniform_history_noise_amplitude (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧ ∀e : Coordinates m (k+1),‖e‖≤δ→∀j : ℕ,
      ‖actualHistoryNoiseCoefficient p q m k D Ac Bc S W j e‖≤C*ρ^j := by
  have hminBc : ∀z : ℂ,‖z‖≤1→(Bc.map Complex.ofRealHom).eval z≠0:=by
    intro z hz
    have hh:=hmin z hz
    simp only [Polynomial.map_mul,Polynomial.eval_mul] at hh
    exact (mul_ne_zero_iff.mp hh).2
  have hcB : PowerSeries.constantCoeff ((D*Bc : ℝ[X]) : PowerSeries ℝ)≠0:=by
    have hh:=hmin 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero] using hh
  have hcBc : PowerSeries.constantCoeff (Bc : PowerSeries ℝ)≠0:=by
    have hh:=hminBc 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero] using hh
  obtain ⟨C0,ρ0,hC0,hρ0,hρ01,hbase⟩:=physical_base_vector_exponential p (q+1) Ac Bc hminBc
  obtain ⟨δ0,C1,ρ1,hδ0,hC1,hρ1,hρ11,hd⟩:=actual_uniform_history_noise_derivative p q m k D Ac Bc
    hAc hA hB hsize hTrueA hTrueB hmin S hS W
  let δ:=min δ0 1
  let ρ:=max ρ0 ρ1
  have hδ : 0<δ:=lt_min hδ0 zero_lt_one
  have hδ1 : δ≤1:=min_le_right _ _
  have hρ : 0<ρ:=hρ0.trans_le (le_max_left _ _)
  have hρlt : ρ<1:=max_lt hρ01 hρ11
  refine ⟨δ,C0+3*C1,ρ,hδ,by positivity,hρ,hρlt,?_⟩
  intro e he j
  have he0 : ‖(0 : Coordinates m (k+1))‖≤δ:=by simpa only [norm_zero] using hδ.le
  have hde : ‖actualHistoryNoiseCoefficient p q m k D Ac Bc S W j e-
      actualHistoryNoiseCoefficient p q m k D Ac Bc S W j 0‖≤3*(C1*ρ1^j)*‖e.1‖:=by
    have hv:=weighted_impulse_variation (fun x=>actualHistoryNoiseCoefficient p q m k D Ac Bc S W j x)
      0 e δ (C1*ρ1^j) hδ1 (by positivity) he0 he
      (fun x hx=>(hd x (hx.trans (min_le_left _ _)) 0 j).1)
      (fun x hx v=>by simpa only [mul_assoc] using (hd x (hx.trans (min_le_left _ _)) v j).2)
    simpa only [sub_zero,Prod.fst_zero,norm_zero,zero_mul,add_zero] using hv
  have hbeta : ‖e.1‖≤1:=(norm_fst_le e).trans (he.trans hδ1)
  have hpow0 : ρ0^j≤ρ^j:=pow_le_pow_left₀ hρ0.le (le_max_left _ _) j
  have hpow1 : ρ1^j≤ρ^j:=pow_le_pow_left₀ hρ1.le (le_max_right _ _) j
  have hb:=hbase j
  rw [←actual_history_zero_parameter p q m k D Ac Bc hcB hcBc S W j] at hb
  have hn:=norm_add_le
    (actualHistoryNoiseCoefficient p q m k D Ac Bc S W j e-actualHistoryNoiseCoefficient p q m k D Ac Bc S W j 0)
    (actualHistoryNoiseCoefficient p q m k D Ac Bc S W j 0)
  rw [sub_add_cancel] at hn
  have hbd:=mul_le_mul_of_nonneg_left hbeta (show 0≤3*(C1*ρ1^j) by positivity)
  nlinarith only [hn,hde,hbd,hb,mul_le_mul_of_nonneg_left hpow0 hC0,
    mul_le_mul_of_nonneg_left hpow1 hC1]

end GramCov.LocalEnergy
