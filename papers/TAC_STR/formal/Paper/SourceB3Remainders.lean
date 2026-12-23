import Paper.SourceActualInformationLower

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace GramCov.RecordMeasure
open Real Matrix Paper002
open scoped BigOperators

/-- The actual perturbation coefficient can be made smaller than half the fixed auxiliary logarithmic gain before choosing c0. -/
theorem strong_energy_small_ball (c B : ℝ) (hc : 0<c) (hB : 0≤B) :
    ∃δstar : ℝ,0<δstar ∧ ∀δ : ℝ,0≤δ→δ≤δstar→B*δ^2≤c/2 := by
  let δstar:=Real.sqrt (c/(2*(B+1)))
  have hp : 0<c/(2*(B+1)):=div_pos hc (by positivity)
  refine ⟨δstar,Real.sqrt_pos.mpr hp,?_⟩
  intro δ hδ hsmall
  have hs:=pow_le_pow_left₀ hδ hsmall 2
  have he : δstar^2=c/(2*(B+1)):=Real.sq_sqrt hp.le
  have hh:=mul_le_mul_of_nonneg_left hs hB
  rw [he] at hh
  have hd : 0<2*(B+1):=by positivity
  have hcB : B*(c/(2*(B+1)))≤c/2:=by
    apply (mul_le_mul_right hd).mp
    field_simp
    nlinarith only [hc.le]
  exact hh.trans hcB

/-- The actual upper and transferred auxiliary lower use a single nonnegative horizon-independent remainder and source-only leading constants. -/
theorem strong_energy_common_remainder (A : ℕ→ℝ) (ell : ℕ→ℝ)
    (c B δ den U D Rlow Rup : ℝ) (hc : 0<c) (hden : 0<den)
    (hU : 0≤U) (hD : 0≤D) (hRl : 0≤Rlow) (hRu : 0≤Rup)
    (hsmall : B*δ^2≤c/2) (hell : ∀N,0≤ell N)
    (hlower : ∀N,((c-B*δ^2)*ell N-Rlow)/den≤A N)
    (hupper : ∀N,A N≤U*(D+ell N)+Rup) :
    let l:=c/(2*den)
    let E:=Rlow/den+U*D+Rup
    0<l ∧ 0≤E ∧ ∀N,l*ell N-E≤A N ∧ A N≤U*ell N+E := by
  dsimp only
  refine ⟨div_pos hc (by positivity),by positivity,?_⟩
  intro N
  have hlo:=(div_le_iff₀ hden).mp (hlower N)
  have hcoeff:=mul_le_mul_of_nonneg_right hsmall (hell N)
  constructor
  · apply (mul_le_mul_right hden).mp
    field_simp
    nlinarith only [hlo,hcoeff,mul_nonneg (mul_nonneg hU hD) hden.le,mul_nonneg hRu hden.le]
  · have hextra : 0≤Rlow/den:=div_nonneg hRl hden.le
    nlinarith only [hupper N,hextra]

/-- A single original entry ratio and two genuinely small probabilistic budgets absorb every B.3 linear and squared-budget remainder. -/
theorem b3_entry_remainder_small (C ε : ℝ) (hC : 0≤C) (hε : 0<ε) :
    ∃ζ Lstar : ℝ,0<ζ ∧ ζ≤1 ∧ 1≤Lstar ∧
      ∀L D J E : ℝ,Lstar≤L→0≤D→0≤J→0≤E→
        D≤ζ*L→J≤ζ*L→E≤ζ*L→
        C*(D+J+E+(D+1)^2/L+1)≤ε*L := by
  let ζ:=min 1 (ε/(8*(C+1)))
  have hζ : 0<ζ:=lt_min zero_lt_one (div_pos hε (by positivity))
  have hζ1 : ζ≤1:=min_le_left _ _
  let Lstar:=max 1 (1/ζ)
  refine ⟨ζ,Lstar,hζ,hζ1,le_max_left _ _,?_⟩
  intro L D J E hL hD hJ hE hDz hJz hEz
  have hL1 : 1≤L:=(le_max_left _ _).trans hL
  have hLp : 0<L:=zero_lt_one.trans_le hL1
  have hInv : 1/ζ≤L:=(le_max_right _ _).trans hL
  have hbase : 1≤ζ*L:=by have hh:=(div_le_iff₀ hζ).mp hInv;nlinarith only [hh]
  have hD1 : D+1≤2*ζ*L:=by linarith only [hDz,hbase]
  have hsq:=pow_le_pow_left₀ (by positivity : 0≤D+1) hD1 2
  have hquad : (D+1)^2/L≤4*ζ*L:=by
    apply (div_le_iff₀ hLp).mpr
    have hz2:=mul_le_mul_of_nonneg_right hζ1 hζ.le
    have hzL:=mul_le_mul_of_nonneg_right hz2 (sq_nonneg L)
    nlinarith only [hsq,hzL]
  have hsum : D+J+E+(D+1)^2/L+1≤8*ζ*L:=by linarith only [hDz,hJz,hEz,hquad,hbase]
  have hzbound : ζ≤ε/(8*(C+1)):=min_le_right _ _
  have hcoeff : 8*C*ζ≤ε:=by
    have hh:=(le_div_iff₀ (by positivity : 0<8*(C+1))).mp hzbound
    nlinarith only [hh,hζ.le]
  have hc:=mul_le_mul_of_nonneg_left hsum hC
  have he:=mul_le_mul_of_nonneg_right hcoeff hLp.le
  nlinarith only [hc,he]

end GramCov.RecordMeasure
