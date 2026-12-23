import Paper.FrozenVariationARX
import Paper.FullHistoryDerivative

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GramCov.FrozenDerivative
open Matrix Real Set Polynomial SourceWeak Paper002.Moment
open scoped BigOperators Topology

theorem actual_frozen_history_response_variation (p q m k : ℕ) (Dcommon Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+Dcommon*Ac-1).natDegree≤p) (hTrueB : (Dcommon*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((Dcommon*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : RLS.Mat m) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧
      ∀e f : Coordinates m (k+1),‖e‖≤δ→‖f‖≤δ→∀r w : ℕ→ℝ,∀Y : ℝ,
      0≤Y→(∀j,|r (j+1)|≤Y)→∀n : ℕ,
      ‖frozenResponse (actualHistoryReferenceCoefficient p q m k Dcommon Ac Bc S W)
          (actualHistoryNoiseCoefficient p q m k Dcommon Ac Bc S W) r w (n+1) f-
        frozenResponse (actualHistoryReferenceCoefficient p q m k Dcommon Ac Bc S W)
          (actualHistoryNoiseCoefficient p q m k Dcommon Ac Bc S W) r w (n+1) e‖≤
        C*(Y*‖f-e‖+(‖(f-e).1‖+‖e.1‖*‖(f-e).2‖)*noiseEnvelope ρ w n) := by
  obtain ⟨δw,Cw,ρw,hδw,hCw,hρw,hρw1,hw⟩:=actual_uniform_history_noise_derivative p q m k
    Dcommon Ac Bc hAc hA hB hsize hTrueA hTrueB hmin S hS W
  obtain ⟨δr,Cr,ρr,hδr,hCr,hρr,hρr1,hr⟩:=actual_uniform_history_reference_derivative p q m k
    Dcommon Ac Bc hTrueA hTrueB hmin S W
  let b:=actualBaseCoefficients p (q+1) (Dcommon*Bc)
  let D:=actualDenominatorOperator p (q+1) m k (1+Dcommon*Ac) (Dcommon*Bc) Ac Bc S W
  have hb:parameterPolynomial b=Dcommon*Bc:=by
    exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (show (Dcommon*Bc).natDegree<p+(q+1)-1+1 by omega)
  have hbase:∀z : ℂ,‖z‖≤1→((parameterPolynomial b).map Complex.ofRealHom).eval z≠0:=by simpa only [hb] using hmin
  obtain ⟨δh,U,V,ρh,hδh,hU,hV,hρh,hρh1,hinv⟩:=affine_inverse_uniform b D hbase
  let δ:=min 1 (min δw (min δr δh))
  let ρ:=max ρw ρr
  let C:=Cr/(1-ρ)+3*Cw
  have hδ:0<δ:=lt_min zero_lt_one (lt_min hδw (lt_min hδr hδh))
  have hδ1:δ≤1:=min_le_left _ _
  have hδw':δ≤δw:=(min_le_right _ _).trans (min_le_left _ _)
  have hδr':δ≤δr:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδh':δ≤δh:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ:0<ρ:=lt_of_lt_of_le hρw (le_max_left _ _)
  have hρ1:ρ<1:=max_lt hρw1 hρr1
  have hden:0<1-ρ:=by linarith
  have hC:0≤C:=add_nonneg (div_nonneg hCr hden.le) (by positivity)
  have hminBc:∀z : ℂ,‖z‖≤1→(Bc.map Complex.ofRealHom).eval z≠0:=by
    intro z hz
    have hh:=hmin z hz
    simp only [Polynomial.map_mul,Polynomial.eval_mul] at hh
    exact (mul_ne_zero_iff.mp hh).2
  have hBc:PowerSeries.constantCoeff (Bc : PowerSeries ℝ)≠0:=by
    have hh:=hminBc 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero] using hh
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro e f he hf r w Y hY hreference n
  have hcurrent:actualHistoryNoiseCoefficient p q m k Dcommon Ac Bc S W 0 f=
      actualHistoryNoiseCoefficient p q m k Dcommon Ac Bc S W 0 e:=by
    rw [actual_history_current_impulse p q m k Dcommon Ac Bc hAc hA hB hsize hTrueA hTrueB
      S hS W f (hinv f (hf.trans hδh')).1 hBc,
      actual_history_current_impulse p q m k Dcommon Ac Bc hAc hA hB hsize hTrueA hTrueB
      S hS W e (hinv e (he.trans hδh')).1 hBc]
  have hgr (j : ℕ):‖actualHistoryReferenceCoefficient p q m k Dcommon Ac Bc S W j f-
      actualHistoryReferenceCoefficient p q m k Dcommon Ac Bc S W j e‖≤Cr*ρ^j*‖f-e‖:=by
    have hh:=impulse_variation (actualHistoryReferenceCoefficient p q m k Dcommon Ac Bc S W j) e f δ
      (Cr*ρr^j) (by positivity) he hf (fun x hx=>(hr x (hx.trans hδr') 0 j).1)
      (fun x hx v=>(hr x (hx.trans hδr') v j).2)
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hρr.le (le_max_right _ _) j) hCr) (norm_nonneg _))
  have hgw (j : ℕ):‖actualHistoryNoiseCoefficient p q m k Dcommon Ac Bc S W j f-
      actualHistoryNoiseCoefficient p q m k Dcommon Ac Bc S W j e‖≤(3*Cw)*ρ^j*(‖(f-e).1‖+‖e.1‖*‖(f-e).2‖):=by
    have hh:=weighted_impulse_variation (actualHistoryNoiseCoefficient p q m k Dcommon Ac Bc S W j) e f δ
      (Cw*ρw^j) hδ1 (by positivity) he hf (fun x hx=>(hw x (hx.trans hδw') 0 j).1)
      (fun x hx v=>(hw x (hx.trans hδw') v j).2)
    have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hρw.le (show ρw≤ρ from le_max_left _ _) j) (show 0≤3*Cw by positivity))
      (show 0≤‖(f-e).1‖+‖e.1‖*‖(f-e).2‖ by positivity)
    exact hh.trans (by nlinarith only [hm])
  have hvar:=frozen_response_variation (actualHistoryReferenceCoefficient p q m k Dcommon Ac Bc S W)
    (actualHistoryNoiseCoefficient p q m k Dcommon Ac Bc S W) r w e f Cr (3*Cw) Y ρ
      hCr (by positivity) hY hρ.le hρ1 hreference hgr hgw hcurrent n
  have henv:0≤noiseEnvelope ρ w n:=noise_envelope_nonnegative ρ hρ.le w n
  have hdir:0≤‖(f-e).1‖+‖e.1‖*‖(f-e).2‖:=by positivity
  have h1:Cr/(1-ρ)≤C:=le_add_of_nonneg_right (by positivity)
  have h2:3*Cw≤C:=le_add_of_nonneg_left (div_nonneg hCr hden.le)
  have hm1:=mul_le_mul_of_nonneg_right h1 (mul_nonneg hY (norm_nonneg (f-e)))
  have hm2:=mul_le_mul_of_nonneg_right h2 (mul_nonneg hdir henv)
  exact hvar.trans (by convert add_le_add hm1 hm2 using 1 <;> ring)

end GramCov.FrozenDerivative
