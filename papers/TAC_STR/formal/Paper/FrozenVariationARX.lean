import Paper.PhysicalStateDerivative
import Paper.ActualReferenceDerivative
import Mathlib.Analysis.Calculus.MeanValue
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GramCov.FrozenDerivative
open Matrix Real Set Polynomial SourceWeak Paper002.Moment
open scoped BigOperators Topology

theorem segment_ball_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e f : E) (δ t : ℝ) (he : ‖e‖≤δ) (hf : ‖f‖≤δ) (ht0 : 0≤t) (ht1 : t≤1) :
    ‖e+t • (f-e)‖≤δ := by
  have hid:e+t • (f-e)=(1-t) • e+t • f:=by module
  rw [hid]
  calc _≤‖(1-t) • e‖+‖t • f‖:=norm_add_le _ _
       _=(1-t)*‖e‖+t*‖f‖:=by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith),abs_of_nonneg ht0]
       _≤δ:=by nlinarith [mul_le_mul_of_nonneg_left he (show 0≤1-t by linarith),mul_le_mul_of_nonneg_left hf ht0]

theorem weighted_segment_direction_bound {m a : ℕ} (e f : Coordinates m a) (δ t : ℝ)
    (hδ : δ≤1) (he : ‖e‖≤δ) (hf : ‖f‖≤δ) (ht0 : 0≤t) (ht1 : t≤1) :
    ‖(f-e).1‖+‖(e+t • (f-e)).1‖*‖(f-e).2‖≤
      3*(‖(f-e).1‖+‖e.1‖*‖(f-e).2‖) := by
  have hα:‖(f-e).2‖≤2:=by
    calc _≤‖f.2‖+‖e.2‖:=norm_sub_le _ _
         _≤2:=by linarith [(norm_snd_le f).trans hf,(norm_snd_le e).trans he]
  have hβ:‖(e+t • (f-e)).1‖≤‖e.1‖+‖(f-e).1‖:=by
    change ‖e.1+t • (f-e).1‖≤_
    have hh:=norm_add_le e.1 (t • (f-e).1)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0] at hh
    nlinarith [norm_nonneg (f-e).1]
  have hm:=mul_le_mul_of_nonneg_right hβ (norm_nonneg (f-e).2)
  nlinarith [mul_nonneg (norm_nonneg e.1) (norm_nonneg (f-e).2),
    mul_le_mul_of_nonneg_left hα (norm_nonneg (f-e).1)]

theorem weighted_impulse_variation {m a : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Coordinates m a→E) (e f : Coordinates m a) (δ C : ℝ)
    (hδ : δ≤1) (hC : 0≤C) (he : ‖e‖≤δ) (hf : ‖f‖≤δ)
    (hd : ∀x,‖x‖≤δ→DifferentiableAt ℝ g x)
    (hb : ∀x,‖x‖≤δ→∀v,‖fderiv ℝ g x v‖≤C*(‖v.1‖+‖x.1‖*‖v.2‖)) :
    ‖g f-g e‖≤3*C*(‖(f-e).1‖+‖e.1‖*‖(f-e).2‖) := by
  have hp (t : ℝ) (ht : t∈Icc (0:ℝ) 1):‖e+t • (f-e)‖≤δ:=segment_ball_bound e f δ t he hf ht.1 ht.2
  have hdcurve (t : ℝ) (ht : t∈Icc (0:ℝ) 1):
      HasDerivAt (fun s : ℝ=>g (e+s • (f-e))) (fderiv ℝ g (e+t • (f-e)) (f-e)) t:=by
    simpa only [one_smul,Function.comp_apply,id_eq] using
      ((hd _ (hp t ht)).hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id t).smul_const (f-e)).const_add e))
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01' (C:=3*C*(‖(f-e).1‖+‖e.1‖*‖(f-e).2‖)) (fun t ht=>(hdcurve t ht).hasDerivWithinAt)
    (fun t ht=>by
      have hpt:=hp t ⟨ht.1,ht.2.le⟩
      have hdir:=weighted_segment_direction_bound e f δ t hδ he hf ht.1 ht.2.le
      exact (hb _ hpt (f-e)).trans (by nlinarith [mul_le_mul_of_nonneg_left hdir hC]))
  simpa only [zero_smul,one_smul,add_zero,add_sub_cancel] using hh

noncomputable def frozenResponse {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {m a : ℕ} (gr gw : ℕ→Coordinates m a→E) (r w : ℕ→ℝ) (n : ℕ) (e : Coordinates m a) : E :=
  ∑j∈Finset.range n,((r (j+1)) • gr (n-1-j) e+(w (j+1)) • gw (n-1-j) e)

noncomputable def noiseEnvelope (ρ : ℝ) (w : ℕ→ℝ) (n : ℕ) : ℝ :=
  ∑j∈Finset.range n,ρ^(n-1-j)*|w (j+1)|

theorem noise_envelope_nonnegative (ρ : ℝ) (hρ : 0≤ρ) (w : ℕ→ℝ) (n : ℕ) :
    0≤noiseEnvelope ρ w n:=Finset.sum_nonneg (fun j hj=>mul_nonneg (pow_nonneg hρ _) (abs_nonneg _))

theorem impulse_variation {m a : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Coordinates m a→E) (e f : Coordinates m a) (δ C : ℝ)
    (hC : 0≤C) (he : ‖e‖≤δ) (hf : ‖f‖≤δ)
    (hd : ∀x,‖x‖≤δ→DifferentiableAt ℝ g x)
    (hb : ∀x,‖x‖≤δ→∀v,‖fderiv ℝ g x v‖≤C*‖v‖) :
    ‖g f-g e‖≤C*‖f-e‖ := by
  have hp (t : ℝ) (ht : t∈Icc (0:ℝ) 1):‖e+t • (f-e)‖≤δ:=segment_ball_bound e f δ t he hf ht.1 ht.2
  have hdcurve (t : ℝ) (ht : t∈Icc (0:ℝ) 1):
      HasDerivAt (fun s : ℝ=>g (e+s • (f-e))) (fderiv ℝ g (e+t • (f-e)) (f-e)) t:=by
    simpa only [one_smul,Function.comp_apply,id_eq] using
      ((hd _ (hp t ht)).hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id t).smul_const (f-e)).const_add e))
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01' (C:=C*‖f-e‖)
    (fun t ht=>(hdcurve t ht).hasDerivWithinAt)
    (fun t ht=>hb _ (hp t ⟨ht.1,ht.2.le⟩) (f-e))
  simpa only [zero_smul,one_smul,add_zero,add_sub_cancel] using hh

theorem frozen_response_variation {m a : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (gr gw : ℕ→Coordinates m a→E) (r w : ℕ→ℝ) (e f : Coordinates m a)
    (Cr Cw Y ρ : ℝ) (hCr : 0≤Cr) (hCw : 0≤Cw) (hY : 0≤Y) (hρ : 0≤ρ) (hρ1 : ρ<1)
    (hr : ∀j,|r (j+1)|≤Y)
    (hgr : ∀j,‖gr j f-gr j e‖≤Cr*ρ^j*‖f-e‖)
    (hgw : ∀j,‖gw j f-gw j e‖≤Cw*ρ^j*(‖(f-e).1‖+‖e.1‖*‖(f-e).2‖))
    (hcurrent : gw 0 f=gw 0 e) (n : ℕ) :
    ‖frozenResponse gr gw r w (n+1) f-frozenResponse gr gw r w (n+1) e‖≤
      (Cr*Y/(1-ρ))*‖f-e‖+Cw*(‖(f-e).1‖+‖e.1‖*‖(f-e).2‖)*noiseEnvelope ρ w n := by
  let Dr:=‖f-e‖
  let Dw:=‖(f-e).1‖+‖e.1‖*‖(f-e).2‖
  have hDw:0≤Dw:=by dsimp only [Dw];positivity
  have heq:frozenResponse gr gw r w (n+1) f-frozenResponse gr gw r w (n+1) e=
      (∑j∈Finset.range (n+1),(r (j+1)) • (gr (n-j) f-gr (n-j) e))+
      (∑j∈Finset.range n,(w (j+1)) • (gw (n-j) f-gw (n-j) e)):=by
    simp only [frozenResponse,Nat.add_sub_cancel,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,smul_sub]
    rw [Finset.sum_range_succ (f:=fun j=>(w (j+1)) • gw (n-j) f),
      Finset.sum_range_succ (f:=fun j=>(w (j+1)) • gw (n-j) e)]
    simp only [Nat.sub_self,hcurrent]
    abel
  have hsum: (∑j∈Finset.range (n+1),ρ^(n-j))≤1/(1-ρ):=by
    have hs:Summable (fun j : ℕ=>ρ^j):=summable_geometric_of_lt_one hρ hρ1
    have hh:=hs.sum_le_tsum (Finset.range (n+1)) (fun j hj=>pow_nonneg hρ j)
    have hrev:(∑j∈Finset.range (n+1),ρ^(n-j))=∑j∈Finset.range (n+1),ρ^j:=by
      simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun j=>ρ^j) (n+1)
    rw [hrev]
    exact hh.trans_eq (by simpa only [one_div] using tsum_geometric_of_lt_one hρ hρ1)
  have href:‖∑j∈Finset.range (n+1),(r (j+1)) • (gr (n-j) f-gr (n-j) e)‖≤(Cr*Y/(1-ρ))*Dr:=by
    calc _≤∑j∈Finset.range (n+1),‖(r (j+1)) • (gr (n-j) f-gr (n-j) e)‖:=norm_sum_le _ _
         _≤∑j∈Finset.range (n+1),Y*(Cr*ρ^(n-j)*Dr):=by
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_smul,Real.norm_eq_abs]
          exact mul_le_mul (hr j) (hgr (n-j)) (norm_nonneg _) hY
         _=(Y*Cr*Dr)*(∑j∈Finset.range (n+1),ρ^(n-j)):=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j hj;ring
         _≤_:=by have hh:=mul_le_mul_of_nonneg_left hsum (show 0≤Y*Cr*Dr by dsimp only [Dr];positivity);convert hh using 1 <;> ring
  have hnoise:‖∑j∈Finset.range n,(w (j+1)) • (gw (n-j) f-gw (n-j) e)‖≤Cw*Dw*noiseEnvelope ρ w n:=by
    calc _≤∑j∈Finset.range n,‖(w (j+1)) • (gw (n-j) f-gw (n-j) e)‖:=norm_sum_le _ _
         _≤∑j∈Finset.range n,|w (j+1)| *(Cw*ρ^(n-1-j)*Dw):=by
          apply Finset.sum_le_sum
          intro j hj
          have hjn:j<n:=Finset.mem_range.mp hj
          have hp:ρ^(n-j)≤ρ^(n-1-j):=by
            rw [show n-j=(n-1-j)+1 by omega,pow_succ]
            exact mul_le_of_le_one_right (pow_nonneg hρ _) hρ1.le
          have hg:‖gw (n-j) f-gw (n-j) e‖≤Cw*ρ^(n-1-j)*Dw:=
            (hgw (n-j)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hCw) hDw)
          rw [norm_smul,Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)
         _=_:=by dsimp only [noiseEnvelope];rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j hj;ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add href hnoise)

theorem actual_frozen_response_variation (p q m k : ℕ) (Dcommon Ac Bc : ℝ[X])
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
      ‖frozenResponse (actualPhysicalReferenceCoefficient p q m k Dcommon Ac Bc S W)
          (actualPhysicalNoiseCoefficient p q m k Dcommon Ac Bc S W) r w (n+1) f-
        frozenResponse (actualPhysicalReferenceCoefficient p q m k Dcommon Ac Bc S W)
          (actualPhysicalNoiseCoefficient p q m k Dcommon Ac Bc S W) r w (n+1) e‖≤
        C*(Y*‖f-e‖+(‖(f-e).1‖+‖e.1‖*‖(f-e).2‖)*noiseEnvelope ρ w n) := by
  obtain ⟨δw,Cw,ρw,hδw,hCw,hρw,hρw1,hw⟩:=actual_uniform_physical_noise_derivative p q m k
    Dcommon Ac Bc hAc hA hB hsize hTrueA hTrueB hmin S hS W
  obtain ⟨δr,Cr,ρr,hδr,hCr,hρr,hρr1,hr⟩:=actual_uniform_physical_reference_derivative p q m k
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
  have hcurrent:actualPhysicalNoiseCoefficient p q m k Dcommon Ac Bc S W 0 f=
      actualPhysicalNoiseCoefficient p q m k Dcommon Ac Bc S W 0 e:=by
    rw [actual_physical_current_impulse p q m k Dcommon Ac Bc hAc hA hB hsize hTrueA hTrueB
      S hS W f (hinv f (hf.trans hδh')).1 hBc,
      actual_physical_current_impulse p q m k Dcommon Ac Bc hAc hA hB hsize hTrueA hTrueB
      S hS W e (hinv e (he.trans hδh')).1 hBc]
  have hgr (j : ℕ):‖actualPhysicalReferenceCoefficient p q m k Dcommon Ac Bc S W j f-
      actualPhysicalReferenceCoefficient p q m k Dcommon Ac Bc S W j e‖≤Cr*ρ^j*‖f-e‖:=by
    have hh:=impulse_variation (actualPhysicalReferenceCoefficient p q m k Dcommon Ac Bc S W j) e f δ
      (Cr*ρr^j) (by positivity) he hf (fun x hx=>(hr x (hx.trans hδr') 0 j).1)
      (fun x hx v=>(hr x (hx.trans hδr') v j).2)
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hρr.le (le_max_right _ _) j) hCr) (norm_nonneg _))
  have hgw (j : ℕ):‖actualPhysicalNoiseCoefficient p q m k Dcommon Ac Bc S W j f-
      actualPhysicalNoiseCoefficient p q m k Dcommon Ac Bc S W j e‖≤(3*Cw)*ρ^j*(‖(f-e).1‖+‖e.1‖*‖(f-e).2‖):=by
    have hh:=weighted_impulse_variation (actualPhysicalNoiseCoefficient p q m k Dcommon Ac Bc S W j) e f δ
      (Cw*ρw^j) hδ1 (by positivity) he hf (fun x hx=>(hw x (hx.trans hδw') 0 j).1)
      (fun x hx v=>(hw x (hx.trans hδw') v j).2)
    have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hρw.le (show ρw≤ρ from le_max_left _ _) j) (show 0≤3*Cw by positivity))
      (show 0≤‖(f-e).1‖+‖e.1‖*‖(f-e).2‖ by positivity)
    exact hh.trans (by nlinarith only [hm])
  have hvar:=frozen_response_variation (actualPhysicalReferenceCoefficient p q m k Dcommon Ac Bc S W)
    (actualPhysicalNoiseCoefficient p q m k Dcommon Ac Bc S W) r w e f Cr (3*Cw) Y ρ
      hCr (by positivity) hY hρ.le hρ1 hreference hgr hgw hcurrent n
  have henv:0≤noiseEnvelope ρ w n:=noise_envelope_nonnegative ρ hρ.le w n
  have hdir:0≤‖(f-e).1‖+‖e.1‖*‖(f-e).2‖:=by positivity
  have h1:Cr/(1-ρ)≤C:=le_add_of_nonneg_right (by positivity)
  have h2:3*Cw≤C:=le_add_of_nonneg_left (div_nonneg hCr hden.le)
  have hm1:=mul_le_mul_of_nonneg_right h1 (mul_nonneg hY (norm_nonneg (f-e)))
  have hm2:=mul_le_mul_of_nonneg_right h2 (mul_nonneg hdir henv)
  exact hvar.trans (by convert add_le_add hm1 hm2 using 1 <;> ring)

end GramCov.FrozenDerivative
