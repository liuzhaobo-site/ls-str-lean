import Mathlib.Data.Real.Basic
set_option autoImplicit false
namespace GramCov.FirCooling

theorem time_cell_member {Ω : Type*} (A : ℕ→Set Ω) (T : Ω→ℕ)
    (k : ℕ) (ω : Ω) (ht : T ω=k) (hA : ω∈A k) : ω∈A (T ω) := by
  simpa only [ht] using hA

theorem time_cell_upper_bound {Ω : Type*} (f : ℕ→Ω→ℝ) (T : Ω→ℕ)
    (k : ℕ) (ω : Ω) (M : ℝ) (ht : T ω=k) (hf : f (T ω) ω≤M) : f k ω≤M := by
  simpa only [ht] using hf
end GramCov.FirCooling
