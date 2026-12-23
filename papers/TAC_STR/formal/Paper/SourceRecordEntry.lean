import Paper.SourceRecordInverse
import Paper.SourceRecordBound
set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix
open scoped BigOperators

theorem source_record_boundary_entry_budget {m r : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X]) (k N : ℕ)
    (q : ℤ → ℝ) (c : Fin m → ℕ → ℝ) (extra : Fin r → ℝ)
    (C V H L ζ : ℝ) (hC : 0≤C) (hV : 0≤V) (hH : 0≤H) (hL : 0<L)
    (hratio : (V+‖WithLp.toLp 2 (Sum.elim extra (actualRecordState P B k (-(k:ℤ)) (N:ℤ) q c))‖^2+
      1+Real.log (1+H/L))/L≤ζ) (hζ : ζ≤1/(2*(C+1))) :
    C*(1+actualRecordEndEnergy P B k (-(k:ℤ)) (N:ℤ) q c)≤L/2 := by
  have hscale:=source_entry_ratio_absorbs_boundary C V H L ζ
    (Sum.elim extra (actualRecordState P B k (-(k:ℤ)) (N:ℤ) q c)) hC hV hH hL hratio hζ
  have hstate:=actual_record_state_energy_in_full_state P B k (-(k:ℤ)) (N:ℤ) q c extra
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hstate 1) hC).trans hscale

end GramCov.RecordMeasure
