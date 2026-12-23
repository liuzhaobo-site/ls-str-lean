import Paper.BurstVaryingEnergy
import Paper.BurstCanonicalPrefix
import Paper.SourceRestartModel
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Matrix Polynomial Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FrozenTracking
open GramCov.GrowthState GramCov.LocalEnergy Paper002.Moment.BurstWindow

theorem source_actual_raw_prefix_energy (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0) :
    ∃δ C : ℝ,0<δ ∧ 0<C ∧ ∀(s₀ : ClosedState p q) (r w : ℕ → ℝ) (T : ℕ),
      (∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j)≠0) →
      (∀j<T,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w j).1.1-truth)‖≤δ) →
      (∑j∈Finset.range T,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀ r w j)‖^2)≤
        C*(GuoBursts.physicalHistorySquare p q s₀+∑j∈Finset.range T,((r j)^2+(w j)^2)) := by
  obtain ⟨δ,C,hδ,hC,hbound⟩:=actual_varying_history_regressor_energy_trimmed p q truth hB
  refine ⟨δ,C,hδ,hC,?_⟩
  intro s₀ r w T hgain hclose
  have hh:=hbound (fun j=>(Paper002.closedRun p q truth s₀ r w j).1.1) (closedHistory p q s₀) r w T hgain hclose
  simp_rw [actual_closed_varying_regressor,coordinate_square_euclidean] at hh
  rw [physical_history_closed_norm] at hh
  exact hh

-- The full physical state at global N is retained, and only j<T needs a valid controller.
theorem source_global_raw_prefix_energy (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0) :
    ∃δ C : ℝ,0<δ ∧ 0<C ∧ ∀(s₀ : ClosedState p q) (r w : ℕ → ℝ) (N T : ℕ),
      (∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w (N+j))≠0) →
      (∀j<T,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w (N+j)).1.1-truth)‖≤δ) →
      (∑j∈Finset.range T,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀ r w (N+j))‖^2)≤
        C*(GuoBursts.physicalHistorySquare p q (Paper002.closedRun p q truth s₀ r w N)+
          ∑j∈Finset.range T,((r (N+j))^2+(w (N+j))^2)) := by
  obtain ⟨δ,C,hδ,hC,hbound⟩:=source_actual_raw_prefix_energy p q truth hB
  refine ⟨δ,C,hδ,hC,?_⟩
  intro s₀ r w N T hgain hclose
  have hg (j : ℕ) (hj : j<T) : Paper002.closedGain p q
      (Paper002.closedRun p q truth (Paper002.closedRun p q truth s₀ r w N) (fun j=>r (N+j)) (fun j=>w (N+j)) j)≠0:=by
    rw [GramCov.Restart.source_closed_run_restart]
    exact hgain j hj
  have he (j : ℕ) (hj : j<T) : ‖WithLp.toLp 2
      ((Paper002.closedRun p q truth (Paper002.closedRun p q truth s₀ r w N) (fun j=>r (N+j)) (fun j=>w (N+j)) j).1.1-truth)‖≤δ:=by
    rw [GramCov.Restart.source_closed_run_restart]
    exact hclose j hj
  have hh:=hbound (Paper002.closedRun p q truth s₀ r w N) (fun j=>r (N+j)) (fun j=>w (N+j)) T hg he
  simpa only [(GramCov.Restart.source_restart_actual_observations p q truth s₀ r w N _).1] using hh

end GramCov.FrozenTracking
