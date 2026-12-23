import Paper.ActualWeakDerivative
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GramCov.FrozenDerivative
open Matrix Polynomial PowerSeries Real Paper002.Moment SourceWeak
open scoped BigOperators Topology

theorem frozen_noise_transfer_decomposition (D Ac Bc dA dB : ℝ[X])
    (hH : PowerSeries.constantCoeff (((1+D*Ac)*(D*Bc+dB)-D*Bc*(D*Ac+dA) : ℝ[X]) : PowerSeries ℝ)≠0)
    (hBc : PowerSeries.constantCoeff (Bc : PowerSeries ℝ)≠0) :
    let H:=((1+D*Ac)*(D*Bc+dB)-D*Bc*(D*Ac+dA) : ℝ[X])
    let N:=Bc*dA-Ac*dB
    ((D*Bc+dB : ℝ[X]) : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹=
      1+(D : PowerSeries ℝ)*(N : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹ ∧
    ((D*Ac+dA : ℝ[X]) : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹=
      (Ac : PowerSeries ℝ)*(Bc : PowerSeries ℝ)⁻¹+
        ((1+D*Ac : ℝ[X]) : PowerSeries ℝ)*(Bc : PowerSeries ℝ)⁻¹*(N : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹ := by
  dsimp only
  let H:=((1+D*Ac)*(D*Bc+dB)-D*Bc*(D*Ac+dA) : ℝ[X])
  let N:=Bc*dA-Ac*dB
  have hHinv:=PowerSeries.mul_inv_cancel (H : PowerSeries ℝ) hH
  have hBcinv:=PowerSeries.inv_mul_cancel (Bc : PowerSeries ℝ) hBc
  have hfirst:(D*Bc+dB : ℝ[X])=H+D*N:=by dsimp only [H,N];ring
  have hsecond:Bc*(D*Ac+dA)=Ac*H+(1+D*Ac)*N:=by dsimp only [H,N];ring
  have hf:((D*Bc+dB : ℝ[X]) : PowerSeries ℝ)=(H : PowerSeries ℝ)+(D : PowerSeries ℝ)*(N : PowerSeries ℝ):=by
    simpa only [Polynomial.coe_add,Polynomial.coe_mul] using congrArg (fun P : ℝ[X]=>(P : PowerSeries ℝ)) hfirst
  have hs:(Bc : PowerSeries ℝ)*((D*Ac+dA : ℝ[X]) : PowerSeries ℝ)=
      (Ac : PowerSeries ℝ)*(H : PowerSeries ℝ)+((1+D*Ac : ℝ[X]) : PowerSeries ℝ)*(N : PowerSeries ℝ):=by
    simpa only [Polynomial.coe_add,Polynomial.coe_mul] using congrArg (fun P : ℝ[X]=>(P : PowerSeries ℝ)) hsecond
  constructor
  · change ((D*Bc+dB : ℝ[X]) : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹=
      1+(D : PowerSeries ℝ)*(N : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹
    rw [hf,add_mul,hHinv]
  · change ((D*Ac+dA : ℝ[X]) : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹=
      (Ac : PowerSeries ℝ)*(Bc : PowerSeries ℝ)⁻¹+
        ((1+D*Ac : ℝ[X]) : PowerSeries ℝ)*(Bc : PowerSeries ℝ)⁻¹*(N : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹
    calc _=(Bc : PowerSeries ℝ)⁻¹*((Bc : PowerSeries ℝ)*
        ((D*Ac+dA : ℝ[X]) : PowerSeries ℝ))*(H : PowerSeries ℝ)⁻¹:=by rw [←mul_assoc,hBcinv,one_mul]
         _=(Bc : PowerSeries ℝ)⁻¹*((Ac : PowerSeries ℝ)*(H : PowerSeries ℝ)+((1+D*Ac : ℝ[X]) : PowerSeries ℝ)*(N : PowerSeries ℝ))*(H : PowerSeries ℝ)⁻¹:=by rw [hs]
         _=_:=by
            calc _=(Ac : PowerSeries ℝ)*(Bc : PowerSeries ℝ)⁻¹*((H : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹)+
                ((1+D*Ac : ℝ[X]) : PowerSeries ℝ)*(Bc : PowerSeries ℝ)⁻¹*(N : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹:=by ring
                 _=_:=by rw [hHinv,mul_one]

theorem frozen_zero_reference_solution (A B Ah Bh : ℝ[X]) (W Y U : PowerSeries ℝ)
    (hH : PowerSeries.constantCoeff ((A*Bh-B*(Ah-1) : ℝ[X]) : PowerSeries ℝ)≠0)
    (hplant : (A : PowerSeries ℝ)*Y=(B : PowerSeries ℝ)*U+W)
    (hce : (Bh : PowerSeries ℝ)*U=((Ah-1 : ℝ[X]) : PowerSeries ℝ)*Y) :
    Y=(Bh : PowerSeries ℝ)*((A*Bh-B*(Ah-1) : ℝ[X]) : PowerSeries ℝ)⁻¹*W ∧
    U=((Ah-1 : ℝ[X]) : PowerSeries ℝ)*((A*Bh-B*(Ah-1) : ℝ[X]) : PowerSeries ℝ)⁻¹*W := by
  let H:=((A*Bh-B*(Ah-1) : ℝ[X]) : PowerSeries ℝ)
  have hHi:=PowerSeries.inv_mul_cancel H hH
  simp only [Polynomial.coe_sub,Polynomial.coe_one] at hce
  have hy:H*Y=(Bh : PowerSeries ℝ)*W:=by
    dsimp only [H]
    simp only [Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_one]
    linear_combination (Bh : PowerSeries ℝ)*hplant+(B : PowerSeries ℝ)*hce
  have hu:H*U=((Ah-1 : ℝ[X]) : PowerSeries ℝ)*W:=by
    dsimp only [H]
    simp only [Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_one]
    linear_combination ((Ah : PowerSeries ℝ)-1)*hplant+(A : PowerSeries ℝ)*hce
  constructor
  · calc Y=H⁻¹*(H*Y):=by rw [←mul_assoc,hHi,one_mul]
         _=H⁻¹*((Bh : PowerSeries ℝ)*W):=by rw [hy]
         _=_:=by ring
  · calc U=H⁻¹*(H*U):=by rw [←mul_assoc,hHi,one_mul]
         _=H⁻¹*(((Ah-1 : ℝ[X]) : PowerSeries ℝ)*W):=by rw [hu]
         _=_:=by ring

end GramCov.FrozenDerivative
