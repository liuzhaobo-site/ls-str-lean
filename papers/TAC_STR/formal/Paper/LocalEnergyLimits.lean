import Paper.LocalNoiseEnvelope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
open Real Filter
open scoped Topology
namespace GramCov.LocalEnergy

theorem local_decay_scale_zero {ι : Type*} (l : Filter ι) (L : ι→ℝ) (γ : ℝ)
    (hL : Tendsto L l atTop) (hγ : γ<1) :
    Tendsto (fun i=>(L i)^(γ-1)) l (𝓝 0) := by
  have hp:=(tendsto_rpow_neg_atTop (by linarith : 0<1-γ)).comp hL
  simpa only [show -(1-γ)=γ-1 by ring] using hp

theorem normalized_weighted_loss_zero {ι : Type*} (l : Filter ι) (L D : ι→ℝ) (γ : ℝ)
    (hL : Tendsto L l atTop) (hD : Tendsto (fun i=>D i/L i) l (𝓝 0)) (hγ : γ<1) :
    Tendsto (fun i=>(D i+1)*(L i)^(γ-1)/L i) l (𝓝 0) := by
  have hi : Tendsto (fun i=>1/L i) l (𝓝 0):=by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp hL
  have hd : Tendsto (fun i=>(D i+1)/L i) l (𝓝 0):=by
    simpa only [div_add_div_same,zero_add] using hD.add hi
  have he : (fun i=>(D i+1)*(L i)^(γ-1)/L i)=
      (fun i=>((D i+1)/L i)*(L i)^(γ-1)):=by funext i;ring
  rw [he]
  simpa only [zero_mul] using hd.mul (local_decay_scale_zero l L γ hL hγ)

theorem normalized_ordinary_loss_zero {ι : Type*} (l : Filter ι) (L D : ι→ℝ)
    (γ E B : ℝ) (hL : Tendsto L l atTop)
    (hD : Tendsto (fun i=>D i/L i) l (𝓝 0)) (hγ : γ<1) :
    Tendsto (fun i=>(E+B*(D i+1)*(L i)^(γ-1))/L i/L i) l (𝓝 0) := by
  have hi : Tendsto (fun i=>1/L i) l (𝓝 0):=by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp hL
  have hw:=normalized_weighted_loss_zero l L D γ hL hD hγ
  have hh:=((hi.const_mul E).mul hi).add ((hw.const_mul B).mul hi)
  have he : (fun i=>(E+B*(D i+1)*(L i)^(γ-1))/L i/L i)=
      (fun i=>E*(1/L i)*(1/L i)+(B*((D i+1)*(L i)^(γ-1)/L i))*(1/L i)):=by
    funext i
    ring
  rw [he]
  simpa only [mul_zero,zero_mul,zero_add] using hh

theorem normalized_tracking_budget_zero {ι : Type*} (l : Filter ι) (L D M U W : ι→ℝ)
    (γ Cη Cε E B R d : ℝ) (hL : Tendsto L l atTop)
    (hD : Tendsto (fun i=>D i/L i) l (𝓝 0)) (hγ : γ<1)
    (hM : Tendsto (fun i=>M i/L i) l (𝓝 0))
    (hU : Tendsto (fun i=>U i/L i) l (𝓝 0))
    (hW : Tendsto (fun i=>W i/L i) l (𝓝 0)) :
    Tendsto (fun i=>
      (2*Cη*(M i+2*U i+2*(Cε*(E+B*(D i+1)*(L i)^(γ-1))*d/L i)+
        2*W i+2*R*(D i+1)*(L i)^(γ-1)))/L i) l (𝓝 0) := by
  have ho:=normalized_ordinary_loss_zero l L D γ E B hL hD hγ
  have hr:=normalized_weighted_loss_zero l L D γ hL hD hγ
  have hh:=(((((hM.add (hU.const_mul 2)).add (ho.const_mul (2*Cε*d))).add
      (hW.const_mul 2)).add (hr.const_mul (2*R))).const_mul (2*Cη))
  have he : (fun i=>
      (2*Cη*(M i+2*U i+2*(Cε*(E+B*(D i+1)*(L i)^(γ-1))*d/L i)+
        2*W i+2*R*(D i+1)*(L i)^(γ-1)))/L i)=
    (fun i=>(2*Cη)*(M i/L i+2*(U i/L i)+(2*Cε*d)*
      ((E+B*(D i+1)*(L i)^(γ-1))/L i/L i)+2*(W i/L i)+
        (2*R)*((D i+1)*(L i)^(γ-1)/L i))) := by
    funext i
    ring
  rw [he]
  simpa only [mul_zero,zero_mul,zero_add] using hh

end GramCov.LocalEnergy
