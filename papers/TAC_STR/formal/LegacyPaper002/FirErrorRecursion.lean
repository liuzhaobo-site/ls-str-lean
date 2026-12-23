import LegacyPaper002.FirInformation
import LegacyPaper002.KnownError

set_option autoImplicit false
open Matrix Polynomial Set
namespace Paper002.Moment

noncomputable def noiseExponent (s : ℝ) : ℝ := (1/s+1/2)/2

theorem noise_exponent_properties (s : ℝ) (hs : 2 < s) (hs3 : s < 3) :
    0 < noiseExponent s ∧ noiseExponent s < 1/2 ∧
    1 < noiseExponent s*s ∧ noiseExponent s*s < 2 ∧
    1 < 2-2*noiseExponent s ∧ 2-2*noiseExponent s < 2 ∧
    noiseExponent s*s-1=(s-2)/4 := by
  have hs0 : 0 < s := by linarith
  have hi0 : 0 < 1/s := one_div_pos.mpr hs0
  have hi1 : 1/s < 1/2 := (div_lt_iff₀ hs0).mpr (by linarith)
  have hid : noiseExponent s*s=(s+2)/4 := by dsimp [noiseExponent];field_simp <;> ring
  dsimp [noiseExponent] at hid ⊢
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem leverage_noise_product (lev L a : ℝ) (hlev : 0 < lev) (hL : 0 < L) :
    lev*lev^(-a)=lev^(1-a) ∧
    Real.sqrt (lev/L)*lev^(-a)=lev^(1/2-a)/Real.sqrt L := by
  constructor
  · calc
      _ = lev^(1:ℝ)*lev^(-a) := by rw [Real.rpow_one]
      _ = lev^(1-a) := by rw [←Real.rpow_add hlev];congr 1 <;> ring
  · rw [Real.sqrt_div hlev.le,div_mul_eq_mul_div,Real.sqrt_eq_rpow,←Real.rpow_add hlev]
    congr 2

theorem leverage_error_recursion (enext e κ A B Y D L a lev Γ w err : ℝ)
    (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0 ≤ B) (hY : 0 ≤ Y)
    (hD : 0 ≤ D) (hL : 0 < L) (hDL : D ≤ L) (ha : 0 < a) (ha2 : a < 1/2)
    (hlev : 0 ≤ lev) (hlevD : lev ≤ D/L) (hΓ : 0 ≤ Γ)
    (hgain : Γ ≤ B*(lev+Real.sqrt (lev/L)*e))
    (hw : 0 < lev → |w| ≤ lev^(-a)) (herr : |err| ≤ Y)
    (hstep : enext ≤ κ*e+A*Γ*(|w|+|err|)) :
    enext ≤ (κ+(A*B*(1+Y))*((D/L)^(1/2-a)/Real.sqrt L))*e+
      (A*B*(1+Y))*lev^(1-a) := by
  by_cases hz : lev=0
  · have hgz : Γ=0 := le_antisymm (by simpa only [hz,zero_div,Real.sqrt_zero,zero_mul,add_zero,mul_zero,zero_add] using hgain) hΓ
    rw [hgz] at hstep
    rw [hz,Real.zero_rpow (by linarith : 1-a ≠ 0),mul_zero,add_zero]
    have hb : 0 ≤ (A*B*(1+Y))*((D/L)^(1/2-a)/Real.sqrt L) := by
      exact mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg (div_nonneg hD hL.le) _) (Real.sqrt_nonneg _))
    nlinarith [mul_nonneg hb he]
  · have hp : 0 < lev := lt_of_le_of_ne hlev (Ne.symm hz)
    have hlev1 : lev ≤ 1 := hlevD.trans ((div_le_one hL).mpr hDL)
    have hpone := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hlev1 (by linarith : -a ≤ 0)
    have hwerr : |w|+|err| ≤ (1+Y)*lev^(-a) := by
      nlinarith [hw hp,mul_le_mul_of_nonneg_left hpone hY]
    have ht := mul_le_mul_of_nonneg_left hwerr (mul_nonneg hA hΓ)
    have hg := mul_le_mul_of_nonneg_left hgain (by positivity : 0 ≤ A*((1+Y)*lev^(-a)))
    have hbase : enext ≤ κ*e+(A*B*(1+Y))*(lev^(1-a)+(lev^(1/2-a)/Real.sqrt L)*e) := by
      have hid := leverage_noise_product lev L a hp hL
      have heq : A*(B*(lev+Real.sqrt (lev/L)*e))*((1+Y)*lev^(-a))=
          (A*B*(1+Y))*(lev^(1-a)+(lev^(1/2-a)/Real.sqrt L)*e) := by
        rw [←hid.1,←hid.2];ring
      nlinarith [hstep,ht,hg,heq]
    have hb := Real.rpow_le_rpow hlev hlevD (by linarith : 0 ≤ 1/2-a)
    have hcoef := div_le_div_of_nonneg_right hb (Real.sqrt_nonneg L)
    have hm := mul_le_mul_of_nonneg_left hcoef (by positivity : 0 ≤ (A*B*(1+Y))*e)
    nlinarith

theorem recursion_coefficient_identity (D L a : ℝ) (hD : 0 ≤ D) (hL : 0 < L) :
    (D/L)^(1/2-a)/Real.sqrt L=D^(1/2-a)*L^(a-1) := by
  rw [Real.div_rpow hD hL.le,Real.sqrt_eq_rpow,div_div,←Real.rpow_add hL]
  have he : (1/2-a)+(1/2:ℝ)=1-a := by ring
  rw [he,div_eq_mul_inv,←Real.rpow_neg hL.le]
  congr 1
  ring

end Paper002.Moment
