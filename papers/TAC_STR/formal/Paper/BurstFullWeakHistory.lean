import Paper.BurstFullStateEndpoint
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Matrix Polynomial Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure
open Paper002.Moment.BurstWindow GramCov.SourceWeak

-- latex/main.tex:325-329,1041-1048. The original weak lags are already a block of the same retained record.
theorem weak_history_in_actual_record {m : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X]) (k N : ℕ)
    (q : ℤ → ℝ) (c : Fin m → ℕ → ℝ) :
    ‖WithLp.toLp 2 (weakEndState q (N:ℤ) k)‖^2≤
      ‖WithLp.toLp 2 (actualRecordState P B k (-(k:ℤ)) (N:ℤ) q c)‖^2 := by
  have hw : weakEndState (fun t=>if -(k:ℤ)≤t then q t else 0) (N:ℤ) k=weakEndState q (N:ℤ) k:=by
    funext i
    simp only [weakEndState]
    rw [if_pos (by have hi:=i.isLt;omega)]
  rw [actualRecordState,GramCov.euclidean_sum_norm_sq,hw]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem actual_full_state_weak_history_bound (p q m k a : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (P : Fin m → ℝ[X]) (cP : Fin m → ℕ → ℝ)
    (F : GramCov.RLS.Mat m) (c : Vec m) (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
    ‖WithLp.toLp 2 (weakEndState qsig (N:ℤ) k)‖^2≤
      ‖WithLp.toLp 2 (actualFullExpandedState p q m k a truth Ac Bc P cP F c V s₀ r w N)‖^2 := by
  dsimp only
  have hh:=actual_full_state_norm_squared p q m k a truth Ac Bc P cP F c V s₀ r w N
  have hw:=weak_history_in_actual_record P Bc k N
    (polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) cP
  nlinarith only [hh,hw,GuoBursts.physical_history_square_nonneg p q (Paper002.closedRun p q truth s₀ r w N),
    sq_nonneg ‖WithLp.toLp 2 (GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w j) N ())‖,
    sq_nonneg ‖WithLp.toLp 2 (actualFullKernelState p q a truth V s₀ r w N)‖]

end GramCov.RecordMeasure
