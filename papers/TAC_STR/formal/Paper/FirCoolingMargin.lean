import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
set_option autoImplicit false
namespace GramCov.FirCooling

theorem cooling_restart_energy_margin (V L dsmall δ : ℝ)
    (hL : 0≤L) (hs : 0≤dsmall) (hd : dsmall≤δ/2)
    (hV : V≤dsmall^2*L/16) : V≤L*δ^2/32 := by
  have hsquare:=pow_le_pow_left₀ hs hd 2
  have hprod:=mul_le_mul_of_nonneg_right hsquare hL
  have hnonneg:=mul_nonneg (sq_nonneg δ) hL
  nlinarith only [hV,hprod,hnonneg]
end GramCov.FirCooling
