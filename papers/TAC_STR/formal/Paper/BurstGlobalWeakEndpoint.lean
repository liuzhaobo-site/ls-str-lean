import Paper.BurstWeakInputEndpoint
import Paper.SourceRestartModel
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real Matrix Polynomial Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FrozenTracking
open GramCov.GrowthState GramCov.SourceWeak Paper002.Moment.BurstWindow

-- latex/main.tex:1034-1055. The actual global q is controlled from the actual physical history at N.
theorem source_global_weak_input_envelope (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (hA : Ac.natDegree≤p) (hBc : Bc.natDegree<q+1) :
    ∃ δ C ρ : ℝ,0<δ ∧ 0<C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(s₀ : ClosedState p q) (r w : ℕ → ℝ) (N T : ℕ) (H L : ℝ),0≤H → 0≤L →
      GuoBursts.physicalHistorySquare p q (Paper002.closedRun p q truth s₀ r w N)≤H^2 →
      (∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w (N+j))≠0) →
      (∀j<T,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w (N+j)).1.1-truth)‖≤δ) →
      (∀j<T,(r (N+j))^2+(w (N+j))^2≤L^2) → ∀n<T,
      |(polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
        polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) ((N+n:ℕ):ℤ)|≤C*ρ^n*H+C*L := by
  obtain ⟨δ,C,ρ,hδ,hC,hρ,hρ1,hinput⟩:=source_transition_weak_input_envelope p q truth hB Ac Bc hAc hA hBc
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro s₀ r w N T H L hH hL hphysical hgain hclose hforce n hn
  have hh:=hinput (Paper002.closedRun p q truth s₀ r w N) (fun j=>r (N+j)) (fun j=>w (N+j))
    T H L hH hL hphysical
    (fun j hj=>by simpa only [GramCov.Restart.source_closed_run_restart] using hgain j hj)
    (fun j hj=>by simpa only [GramCov.Restart.source_closed_run_restart] using hclose j hj)
    hforce n hn
  rw [actual_weak_input_pairing p q Ac Bc hAc hA hBc] at hh ⊢
  rw [(GramCov.Restart.source_restart_actual_observations p q truth s₀ r w N n).1] at hh
  exact hh

end GramCov.FrozenTracking
