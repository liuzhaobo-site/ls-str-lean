import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace GramCov

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem annihilator_output (A B Ah Bh : R) (Y U W ref rem : M)
    (plant : A • Y = B • U + W)
    (control : Bh • U - (Ah - 1) • Y = ref + rem) :
    (A * Bh - B * (Ah - 1)) • Y = B • (ref + rem) + Bh • W := by
  calc
    _ = Bh • (A • Y) - B • ((Ah - 1) • Y) := by module
    _ = Bh • (B • U + W) - B • ((Ah - 1) • Y) := by rw [plant]
    _ = B • (Bh • U - (Ah - 1) • Y) + Bh • W := by module
    _ = _ := by rw [control]

theorem annihilator_input (A B Ah Bh : R) (Y U W ref rem : M)
    (plant : A • Y = B • U + W)
    (control : Bh • U - (Ah - 1) • Y = ref + rem) :
    (A * Bh - B * (Ah - 1)) • U = A • (ref + rem) + (Ah - 1) • W := by
  calc
    _ = A • (Bh • U - (Ah - 1) • Y) + (Ah - 1) • (A • Y - B • U) := by module
    _ = _ := by rw [control, plant]; module

theorem annihilator_coefficient (A B dA dB : R) :
    (B + dB) - (A * (B + dB) - B * (A + dA - 1)) =
      B * dA - (A - 1) * dB := by ring

theorem annihilator_residual (A B Ah Bh : R) (Y U W ref rem : M)
    (plant : A • Y = B • U + W)
    (control : Bh • U - (Ah - 1) • Y = ref + rem) :
    (A * Bh - B * (Ah - 1)) • (Y - ref - W) =
      (B - (A * Bh - B * (Ah - 1))) • ref +
      (Bh - (A * Bh - B * (Ah - 1))) • W + B • rem := by
  have h := annihilator_output A B Ah Bh Y U W ref rem plant control
  rw [smul_sub, smul_sub, h]
  module

end GramCov
