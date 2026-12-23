import Paper.SourceCoordinateMatrix
import LegacyPaper002.BurstKernelTransfer
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak GramCov.LocalEnergy Paper002.Moment.BurstWindow

theorem source_actual_weak_lag_vector (p q k : ℕ) (Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (truth : Vec (p+(q+1))) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    (weakAppendMatrix p (q+1) k Ac Bc)ᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w n=
      fun i : Fin (k+1)=>(polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
        polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) ((n:ℤ)-(i:ℤ)) := by
  rw [actual_regressor_signal_coordinates]
  funext i
  exact weak_append_signal_lags p (q+1) k Ac Bc hAc hA hB _ _ (n:ℤ) i

-- latex/main.tex:1001. Same original q, without a stable inverse or new history term on the short burst window.
theorem source_actual_weak_window_energy (p q k : ℕ) (Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1) :
    ∃C : ℝ,0≤C ∧ ∀(truth : Vec (p+(q+1))) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N d : ℕ),
      (∑t∈Finset.range d,‖WithLp.toLp 2 (fun i : Fin (k+1)=>
        (polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
          polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) (((N+t:ℕ):ℤ)-(i:ℤ)))‖^2)≤
        C*(∑t∈Finset.range d,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀ r w (N+t))‖^2) := by
  let A:=(weakAppendMatrix p (q+1) k Ac Bc)ᵀ
  let C:=‖GramCov.euclideanOperator A‖^2
  refine ⟨C,sq_nonneg _,?_⟩
  intro truth s₀ r w N d
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  rw [←source_actual_weak_lag_vector p q k Ac Bc hAc hA hB truth s₀ r w (N+t)]
  have hh:=(GramCov.euclideanOperator A).le_opNorm
    (WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀ r w (N+t)))
  rw [GramCov.euclidean_operator_apply] at hh
  have hs:=pow_le_pow_left₀ (norm_nonneg _) hh 2
  simpa only [mul_pow] using hs

end GramCov.RecordMeasure
