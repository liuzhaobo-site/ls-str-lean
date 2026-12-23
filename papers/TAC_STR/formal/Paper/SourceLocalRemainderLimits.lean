import Paper.SourceLocalJointProbability
import Paper.LocalIncrementEnergy

set_option autoImplicit false
set_option maxHeartbeats 3000000
open Real Filter
open scoped Topology
namespace GramCov.LocalEnergy

theorem local_joint_remainder_limits {ι : Type*} (l : Filter ι) (L D M : ι→ℝ)
    (γ ν η A B R Cη Cεe Ee Cεb Eb d Cu Br ρb κ Ct s K σ : ℝ)
    (hL : Tendsto L l atTop) (hD : Tendsto (fun i=>D i/L i) l (𝓝 0))
    (hM : Tendsto (fun i=>M i/L i) l (𝓝 0)) (hγ : γ<1) (hγs : 1<γ*s/2) (hA : 0<A) :
    let Bval:=fun i=>B*(D i+1)*(L i)^(γ-1)
    let loss:=fun i=>R*(D i+1)*(L i)^(γ-1)
    let S:=fun i=>2*Cη*(M i+2*ν+2*(Cεe*(Ee+Bval i)*d/L i)+2*A*ν+2*loss i)
    let hs:=fun i=>Cu*(A*(L i)^(γ-1)+(Br/(1-ρb))/L i+S i/L i)
    let inc:=fun i=>2*(Cεb*(Eb+Bval i)*d/L i+Cεb*Eb*d/L i*S i+ν)
    let weighted:=fun i=>2*(loss i+A*ν)
    let err:=fun i=>η+(κ*d/L i+Ct*(L i)^(γ-1))/ν+
      2*(K*((1-σ)⁻¹)^s*(1+1/(γ*s/2-1)))/(A^(s/2)*(L i)^(γ*s/2-1))
    Tendsto (fun i=>S i/L i) l (𝓝 0) ∧ Tendsto hs l (𝓝 0) ∧
      Tendsto inc l (𝓝 (2*ν)) ∧ Tendsto (fun i=>weighted i/L i) l (𝓝 0) ∧ Tendsto err l (𝓝 η) := by
  dsimp only
  let Bval:=fun i=>B*(D i+1)*(L i)^(γ-1)
  let loss:=fun i=>R*(D i+1)*(L i)^(γ-1)
  let S:=fun i=>2*Cη*(M i+2*ν+2*(Cεe*(Ee+Bval i)*d/L i)+2*A*ν+2*loss i)
  have hi : Tendsto (fun i=>1/L i) l (𝓝 0):=by simpa only [one_div] using tendsto_inv_atTop_zero.comp hL
  have hν : Tendsto (fun i=>ν/L i) l (𝓝 0):=by simpa only [mul_zero,mul_one_div] using hi.const_mul ν
  have hAν : Tendsto (fun i=>(A*ν)/L i) l (𝓝 0):=by simpa only [mul_zero,mul_one_div] using hi.const_mul (A*ν)
  have hS : Tendsto (fun i=>S i/L i) l (𝓝 0):=by
    convert normalized_tracking_budget_zero l L D M (fun _=>ν) (fun _=>A*ν)
      γ Cη Cεe Ee B R d hL hD hγ hM hν hAν using 1 <;> funext i <;> dsimp only [S,Bval,loss] <;> ring
  have hhs:=uniform_leverage_budget_zero l L S γ Cu A (Br/(1-ρb)) hL hγ hS
  have hOrd:=ordinary_loss_remainder_zero l L D γ Eb B hL hD hγ
  have hInc:=(((hOrd.const_mul (Cεb*d)).add (hS.const_mul (Cεb*Eb*d))).add_const ν).const_mul 2
  have heInc : (fun i=>2*(Cεb*(Eb+Bval i)*d/L i+Cεb*Eb*d/L i*S i+ν))=
      (fun i=>2*((Cεb*d)*((Eb+B*(D i+1)*(L i)^(γ-1))/L i)+(Cεb*Eb*d)*(S i/L i)+ν)):=by
    funext i;dsimp only [Bval];ring
  have hW:=((normalized_weighted_loss_zero l L D γ hL hD hγ).const_mul R).add hAν
  have heW : (fun i=>2*(loss i+A*ν)/L i)=(fun i=>2*(R*((D i+1)*(L i)^(γ-1)/L i)+(A*ν)/L i)):=by
    funext i;dsimp only [loss];ring
  have hEn : Tendsto (fun i=>(κ*d/L i+Ct*(L i)^(γ-1))/ν) l (𝓝 0):=by
    have hn:=((hi.const_mul (κ*d)).add ((local_decay_scale_zero l L γ hL hγ).const_mul Ct)).div_const ν
    simpa only [mul_zero,zero_add,zero_div,mul_one_div] using hn
  have hEv:=noise_envelope_error_tendsto_zero l L hL s γ (2*(K*((1-σ)⁻¹)^s)) A hγs hA
  refine ⟨hS,hhs,?_,?_,?_⟩
  · rw [heInc]
    simpa only [mul_zero,zero_add] using hInc
  · rw [heW]
    simpa only [mul_zero,zero_add] using hW.const_mul 2
  · have he : (fun i=>η+(κ*d/L i+Ct*(L i)^(γ-1))/ν+
        2*(K*((1-σ)⁻¹)^s*(1+1/(γ*s/2-1)))/(A^(s/2)*(L i)^(γ*s/2-1)))=
      (fun i=>η+(κ*d/L i+Ct*(L i)^(γ-1))/ν+
        ((2*(K*((1-σ)⁻¹)^s))*(1+1/(γ*s/2-1)))/(A^(s/2)*(L i)^(γ*s/2-1))):=by funext i;ring
    rw [he]
    simpa only [add_zero] using (hEn.const_add η).add hEv


theorem local_joint_remainder_thresholds {ι : Type*} (l : Filter ι) (L D M : ι→ℝ)
    (γ ν η A B R Cη Cεe Ee Cεb Eb d Cu Br ρb κ Ct s K σ ε ζ : ℝ)
    (hL : Tendsto L l atTop) (hD : Tendsto (fun i=>D i/L i) l (𝓝 0))
    (hM : Tendsto (fun i=>M i/L i) l (𝓝 0)) (hγ : γ<1) (hγs : 1<γ*s/2) (hA : 0<A)
    (hε : 0<ε) (hν : 2*ν<ε) (hη : η<ζ) :
    let Bval:=fun i=>B*(D i+1)*(L i)^(γ-1)
    let loss:=fun i=>R*(D i+1)*(L i)^(γ-1)
    let S:=fun i=>2*Cη*(M i+2*ν+2*(Cεe*(Ee+Bval i)*d/L i)+2*A*ν+2*loss i)
    let hs:=fun i=>Cu*(A*(L i)^(γ-1)+(Br/(1-ρb))/L i+S i/L i)
    let inc:=fun i=>2*(Cεb*(Eb+Bval i)*d/L i+Cεb*Eb*d/L i*S i+ν)
    let weighted:=fun i=>2*(loss i+A*ν)
    let err:=fun i=>η+(κ*d/L i+Ct*(L i)^(γ-1))/ν+
      2*(K*((1-σ)⁻¹)^s*(1+1/(γ*s/2-1)))/(A^(s/2)*(L i)^(γ*s/2-1))
    ∀ᶠi in l,0<L i ∧ D i≤L i ∧ S i≤L i ∧ 4*Cη*(Cεe*Ee*d)≤L i ∧ hs i≤1 ∧
      S i≤ε*L i ∧ hs i≤ε ∧ inc i≤ε ∧ weighted i≤ε*L i ∧ err i≤ζ := by
  dsimp only
  let Bval:=fun i=>B*(D i+1)*(L i)^(γ-1)
  let loss:=fun i=>R*(D i+1)*(L i)^(γ-1)
  let S:=fun i=>2*Cη*(M i+2*ν+2*(Cεe*(Ee+Bval i)*d/L i)+2*A*ν+2*loss i)
  let hs:=fun i=>Cu*(A*(L i)^(γ-1)+(Br/(1-ρb))/L i+S i/L i)
  let inc:=fun i=>2*(Cεb*(Eb+Bval i)*d/L i+Cεb*Eb*d/L i*S i+ν)
  let weighted:=fun i=>2*(loss i+A*ν)
  let err:=fun i=>η+(κ*d/L i+Ct*(L i)^(γ-1))/ν+
    2*(K*((1-σ)⁻¹)^s*(1+1/(γ*s/2-1)))/(A^(s/2)*(L i)^(γ*s/2-1))
  obtain ⟨hS,hhs,hinc,hw,he⟩:=local_joint_remainder_limits l L D M γ ν η A B R Cη Cεe Ee Cεb Eb d Cu Br ρb κ Ct s K σ hL hD hM hγ hγs hA
  filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ)),hL.eventually (eventually_ge_atTop (4*Cη*(Cεe*Ee*d))),
    hD.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),hS.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    hhs.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),hS.eventually (gt_mem_nhds hε),
    hhs.eventually (gt_mem_nhds hε),hinc.eventually (gt_mem_nhds hν),hw.eventually (gt_mem_nhds hε),he.eventually (gt_mem_nhds hη)]
    with i hLp hlarge hDL hSL hh1 hSε hhε hiε hwε heζ
  refine ⟨hLp,?_,?_,hlarge,hh1.le,?_,hhε.le,hiε.le,?_,heζ.le⟩
  · simpa only [one_mul] using (div_le_iff₀ hLp).mp hDL.le
  · simpa only [one_mul] using (div_le_iff₀ hLp).mp hSL.le
  · exact (div_le_iff₀ hLp).mp hSε.le
  · exact (div_le_iff₀ hLp).mp hwε.le

end GramCov.LocalEnergy
