import Paper.RecordCorrection

set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix
open scoped BigOperators

abbrev ActualRecordStateIndex {m : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X]) (k : ℕ) :=
  Fin k ⊕ (Σ s : Fin m,Fin (P s).natDegree ⊕ Fin B.natDegree)

noncomputable def actualRecordState {m : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X]) (k : ℕ)
    (a b : ℤ) (q : ℤ → ℝ) (c : Fin m → ℕ → ℝ) : ActualRecordStateIndex P B k → ℝ :=
  Sum.elim (weakEndState (fun t=>if a≤t then q t else 0) b k)
    (fun s=>boundaryState (P s.1) B (fun t=>if a≤t then q t else 0) (preservedResponse a q (c s.1)) b s.2)

theorem actual_record_state_norm_squared {m : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X]) (k : ℕ)
    (a b : ℤ) (q : ℤ → ℝ) (c : Fin m → ℕ → ℝ) :
    ‖WithLp.toLp 2 (actualRecordState P B k a b q c)‖^2=actualRecordEndEnergy P B k a b q c := by
  rw [actualRecordState,euclidean_sum_norm_sq]
  unfold actualRecordEndEnergy
  congr 1
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_sigma]
  rfl

theorem actual_record_state_energy_in_full_state {m r : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X]) (k : ℕ)
    (a b : ℤ) (q : ℤ → ℝ) (c : Fin m → ℕ → ℝ) (extra : Fin r → ℝ) :
    actualRecordEndEnergy P B k a b q c≤
      ‖WithLp.toLp 2 (Sum.elim extra (actualRecordState P B k a b q c))‖^2 := by
  rw [euclidean_sum_norm_sq,actual_record_state_norm_squared]
  exact le_add_of_nonneg_left (sq_nonneg _)

end GramCov.RecordMeasure
