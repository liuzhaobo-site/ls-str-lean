import Paper.SourceB3Remainders
set_option autoImplicit false
namespace GramCov.RecordMeasure
open Real

/-- The one actual strong-energy remainder and the actual Q-window error are absorbed by the same original entry ratio and two small random budgets. -/
theorem b3_common_remainder_absorption (a0 av ad ar ae aq tE tB t0 : ℝ)
    (ha0 : 0≤a0) (hav : 0≤av) (had : 0≤ad) (har : 0≤ar) (hae : 0≤ae) (haq : 0≤aq)
    (htE : 0≤tE) (htB : 0≤tB) (ht0 : 0≤t0) (ε : ℝ) (hε : 0<ε) :
    ∃ζ Lstar : ℝ,0<ζ ∧ ζ≤1 ∧ 1≤Lstar ∧ ∀L D V R E : ℝ,
      Lstar≤L→0≤D→0≤V→V≤D→0≤R→0≤E→D≤ζ*L→R≤ζ*L→E≤ζ*L→
      let Eb:=a0+av*V+ad*D+ar*R+ae*E+aq*(D+1)^2/L
      Eb≤ε*L ∧ tE*E+tB*Eb+t0≤L/2 := by
  let A:=a0+av+ad+ar+ae+aq
  let B:=tE+tB*A+t0
  let C:=A+2*B+1
  have hA : 0≤A:=by dsimp only [A];positivity
  have hB : 0≤B:=by dsimp only [B];positivity
  have hC : 0≤C:=by dsimp only [C];positivity
  obtain ⟨ζ,Lstar,hζ,hζ1,hLs,hsmall⟩:=b3_entry_remainder_small C (min ε 1) hC (lt_min hε zero_lt_one)
  refine ⟨ζ,Lstar,hζ,hζ1,hLs,?_⟩
  intro L D V R E hL hD hV hVD hR hE hDz hRz hEz
  dsimp only
  have hL1 : 1≤L:=hLs.trans hL
  have hLp : 0<L:=zero_lt_one.trans_le hL1
  let W:=D+R+E+(D+1)^2/L+1
  have hq : 0≤(D+1)^2/L:=div_nonneg (sq_nonneg _) hLp.le
  have hW : 0≤W:=by dsimp only [W];positivity
  have hDW : D≤W:=by dsimp only [W];linarith only [hR,hE,hq]
  have hRW : R≤W:=by dsimp only [W];linarith only [hD,hE,hq]
  have hEW : E≤W:=by dsimp only [W];linarith only [hD,hR,hq]
  have hqW : (D+1)^2/L≤W:=by dsimp only [W];linarith only [hD,hR,hE]
  have h1W : 1≤W:=by dsimp only [W];linarith only [hD,hR,hE,hq]
  let Eb:=a0+av*V+ad*D+ar*R+ae*E+aq*(D+1)^2/L
  have hEb : Eb≤A*W:=by
    have h0:=mul_le_mul_of_nonneg_left h1W ha0
    have hv:=mul_le_mul_of_nonneg_left (hVD.trans hDW) hav
    have hd:=mul_le_mul_of_nonneg_left hDW had
    have hr:=mul_le_mul_of_nonneg_left hRW har
    have he:=mul_le_mul_of_nonneg_left hEW hae
    have hquad:=mul_le_mul_of_nonneg_left hqW haq
    calc
      Eb=a0*1+av*V+ad*D+ar*R+ae*E+aq*((D+1)^2/L):=by dsimp only [Eb];ring
      _≤a0*W+av*W+ad*W+ar*W+ae*W+aq*W:=by linarith only [h0,hv,hd,hr,he,hquad]
      _=A*W:=by dsimp only [A];ring
  have hmat : tE*E+tB*Eb+t0≤B*W:=by
    have he:=mul_le_mul_of_nonneg_left hEW htE
    have hb:=mul_le_mul_of_nonneg_left hEb htB
    have h0:=mul_le_mul_of_nonneg_left h1W ht0
    dsimp only [B]
    nlinarith only [he,hb,h0]
  have hCW : C*W≤min ε 1*L:=hsmall L D R E hL hD hR hE hDz hRz hEz
  have hAC : A*W≤C*W:=mul_le_mul_of_nonneg_right (by dsimp only [C];linarith only [hB]) hW
  have hBC : 2*(B*W)≤C*W:=by
    have hh:=mul_le_mul_of_nonneg_right (show 2*B≤C by dsimp only [C];linarith only [hA]) hW
    nlinarith only [hh]
  refine ⟨hEb.trans (hAC.trans (hCW.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hLp.le))),?_⟩
  have hCL : C*W≤L:=hCW.trans (by nlinarith only [mul_le_mul_of_nonneg_right (min_le_right ε 1) hLp.le])
  nlinarith only [hmat,hBC,hCL]

end GramCov.RecordMeasure
