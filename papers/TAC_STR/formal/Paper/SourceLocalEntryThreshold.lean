import Paper.SourceLocalRemainderLimits

set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Filter Set
open scoped Topology
namespace GramCov.LocalEnergy

theorem local_joint_finite_entry_threshold (γ ν η A B R Cη Cεe Ee Cεb Eb d Cu Br ρb κ Ct s K σ ε ζprob : ℝ)
    (hγ : γ<1) (hγs : 1<γ*s/2) (hA : 0<A) (hε : 0<ε) (hν : 2*ν<ε) (hη : η<ζprob)
    (hCη : 0≤Cη) (hCu : 0≤Cu) (hCεb : 0≤Cεb) (hEb : 0≤Eb) (hd : 0≤d) :
    ∃Lstar ζentry : ℝ,1≤Lstar ∧ 0<ζentry ∧
      ∀L D M : ℝ,Lstar≤L→0≤D→M≤D→D/L≤ζentry→
      let Bval:=B*(D+1)*L^(γ-1)
      let loss:=R*(D+1)*L^(γ-1)
      let S:=2*Cη*(M+2*ν+2*(Cεe*(Ee+Bval)*d/L)+2*A*ν+2*loss)
      let hs:=Cu*(A*L^(γ-1)+(Br/(1-ρb))/L+S/L)
      let inc:=2*(Cεb*(Eb+Bval)*d/L+Cεb*Eb*d/L*S+ν)
      let weighted:=2*(loss+A*ν)
      let err:=η+(κ*d/L+Ct*L^(γ-1))/ν+2*(K*((1-σ)⁻¹)^s*(1+1/(γ*s/2-1)))/(A^(s/2)*L^(γ*s/2-1))
      D≤L ∧ S≤L ∧ 4*Cη*(Cεe*Ee*d)≤L ∧ hs≤1 ∧ S≤ε*L ∧ hs≤ε ∧ inc≤ε ∧ weighted≤ε*L ∧ err≤ζprob := by
  let l : Filter (ℝ×ℝ):=atTop ×ˢ 𝓝 (0:ℝ)
  have hL : Tendsto (fun i : ℝ×ℝ=>i.1) l atTop:=tendsto_fst
  have hratio : Tendsto (fun i : ℝ×ℝ=>i.2*i.1/i.1) l (𝓝 0):=by
    have he : (fun i : ℝ×ℝ=>i.2) =ᶠ[l] (fun i=>i.2*i.1/i.1):=by
      filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ))] with i hi
      exact (mul_div_cancel_right₀ i.2 (ne_of_gt hi)).symm
    exact tendsto_snd.congr' he
  have ht:=local_joint_remainder_thresholds l (fun i : ℝ×ℝ=>i.1) (fun i=>i.2*i.1) (fun i=>i.2*i.1)
    γ ν η A B R Cη Cεe Ee Cεb Eb d Cu Br ρb κ Ct s K σ ε ζprob hL hratio hratio hγ hγs hA hε hν hη
  obtain ⟨U,hU,V,hV,hUV⟩:=Filter.mem_prod_iff.mp ht
  obtain ⟨L0,hL0⟩:=Filter.mem_atTop_sets.mp hU
  obtain ⟨a,ha,hVa⟩:=Metric.mem_nhds_iff.mp hV
  refine ⟨max L0 1,a/2,le_max_right _ _,by positivity,?_⟩
  intro L D M hLL hD hMD hratioD
  have hLp : 0<L:=zero_lt_one.trans_le ((le_max_right L0 1).trans hLL)
  have hx : D/L∈Metric.ball (0:ℝ) a:=by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hD hLp.le)]
    exact hratioD.trans_lt (by linarith)
  have hentry:=hUV (show (L,D/L)∈U×ˢ V from ⟨hL0 L ((le_max_left _ _).trans hLL),hVa hx⟩)
  have hcancel : D/L*L=D:=div_mul_cancel₀ D (ne_of_gt hLp)
  simp only [Set.mem_setOf_eq,Prod.fst,Prod.snd] at hentry
  dsimp only
  rw [hcancel] at hentry
  let Bval:=B*(D+1)*L^(γ-1)
  let loss:=R*(D+1)*L^(γ-1)
  let S:=2*Cη*(M+2*ν+2*(Cεe*(Ee+Bval)*d/L)+2*A*ν+2*loss)
  let SD:=2*Cη*(D+2*ν+2*(Cεe*(Ee+Bval)*d/L)+2*A*ν+2*loss)
  have hS : S≤SD:=mul_le_mul_of_nonneg_left (by linarith only [hMD]) (by positivity)
  have hh : Cu*(A*L^(γ-1)+(Br/(1-ρb))/L+S/L)≤Cu*(A*L^(γ-1)+(Br/(1-ρb))/L+SD/L):=by
    exact mul_le_mul_of_nonneg_left (add_le_add_left (div_le_div_of_nonneg_right hS hLp.le) _) hCu
  have hi : 2*(Cεb*(Eb+Bval)*d/L+Cεb*Eb*d/L*S+ν)≤2*(Cεb*(Eb+Bval)*d/L+Cεb*Eb*d/L*SD+ν):=by
    have hc : 0≤Cεb*Eb*d/L:=div_nonneg (mul_nonneg (mul_nonneg hCεb hEb) hd) hLp.le
    exact mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left hS hc) _) _) (by norm_num)
  exact ⟨hentry.2.1,hS.trans hentry.2.2.1,hentry.2.2.2.1,hh.trans hentry.2.2.2.2.1,
    hS.trans hentry.2.2.2.2.2.1,hh.trans hentry.2.2.2.2.2.2.1,hi.trans hentry.2.2.2.2.2.2.2.1,
    hentry.2.2.2.2.2.2.2.2.1,hentry.2.2.2.2.2.2.2.2.2⟩

end GramCov.LocalEnergy
