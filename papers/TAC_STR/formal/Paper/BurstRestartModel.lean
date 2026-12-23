import Paper.BurstRestartKernel
import Paper.SourceRestartModel
import Paper.ObservedInitialState
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FrozenTracking
open GramCov.LocalEnergy Paper002.Moment.BurstWindow

-- latex/main.tex:995-1038. The full real past used by χ_N is also a valid predictable LS restart state.
theorem actual_restart_history_coordinates (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N i : ℕ) :
    (actualRestartPastState p q truth s₀ r w N).2.1 i=
      (if i<N+p then (Paper002.closedRun p q truth s₀ r w N).2.1 i else 0) ∧
    (actualRestartPastState p q truth s₀ r w N).2.2 i=
      (if i<N+q then (Paper002.closedRun p q truth s₀ r w N).2.2 i else 0) := by
  have he : (N:ℤ)+(-(i:ℤ)-1)=(N:ℤ)-(i:ℤ)-1 := by ring
  constructor
  · change observedOutputSignal p q truth s₀ r w ((N:ℤ)+(-(i:ℤ)-1))=_
    rw [he,observedOutputSignal]
    by_cases hi : i<N+p
    · rw [if_pos (by omega),if_pos hi,actual_output_signal_history]
    · rw [if_neg (by omega),if_neg hi]
  · change observedInputSignal p q truth s₀ r w ((N:ℤ)+(-(i:ℤ)-1))=_
    rw [he,observedInputSignal]
    by_cases hi : i<N+q
    · rw [if_pos (by omega),if_pos hi,actual_input_signal_history]
    · rw [if_neg (by omega),if_neg hi]

theorem actual_restart_same_observed (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    sameObservedState p q (actualRestartPastState p q truth s₀ r w N)
      (Paper002.closedRun p q truth s₀ r w N) := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    exact (actual_restart_history_coordinates p q truth s₀ r w N i).1.trans (if_pos (by omega))
  · intro i hi
    exact (actual_restart_history_coordinates p q truth s₀ r w N i).2.trans (if_pos (by omega))

theorem actual_restart_run_same_observed (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N n : ℕ) :
    sameObservedState p q
      (Paper002.closedRun p q truth (actualRestartPastState p q truth s₀ r w N)
        (fun j=>r (N+j)) (fun j=>w (N+j)) n)
      (Paper002.closedRun p q truth s₀ r w (N+n)) := by
  rw [←GramCov.Restart.source_closed_run_restart p q truth s₀ r w N n]
  induction n with
  | zero=>exact actual_restart_same_observed p q truth s₀ r w N
  | succ n ih=>exact same_observed_step p q truth _ _ ih _ _

theorem actual_restart_past_state_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[F 0] s₀) (r w : ℕ → Ω → ℝ)
    (hr : ∀ j,Measurable[F 0] (r j)) (hw : ∀ j,Measurable[F (j+1)] (w j)) (N : ℕ) :
    Measurable[F N] (fun ω=>actualRestartPastState p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N) := by
  have hrun:=source_closed_run_adapted F p q truth s₀ hs₀ r w hr hw N
  letI : MeasurableSpace Ω:=F N
  apply hrun.fst.prodMk
  apply Measurable.prodMk
  · change Measurable[F N] (fun ω=>(actualRestartPastState p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).2.1)
    apply measurable_pi_iff.mpr
    intro i
    have he : (fun ω=>(actualRestartPastState p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).2.1 i)=
        fun ω=>if i<N+p then (Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).2.1 i else 0 := by
      funext ω
      exact (actual_restart_history_coordinates p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N i).1
    rw [he]
    by_cases hi : i<N+p
    · simpa only [if_pos hi] using (measurable_pi_apply i).comp hrun.snd.fst
    · simpa only [if_neg hi] using (measurable_const : Measurable[F N] (fun (_ : Ω)=>(0:ℝ)))
  · change Measurable[F N] (fun ω=>(actualRestartPastState p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).2.2)
    apply measurable_pi_iff.mpr
    intro i
    have he : (fun ω=>(actualRestartPastState p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).2.2 i)=
        fun ω=>if i<N+q then (Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).2.2 i else 0 := by
      funext ω
      exact (actual_restart_history_coordinates p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N i).2
    rw [he]
    by_cases hi : i<N+q
    · simpa only [if_pos hi] using (measurable_pi_apply i).comp hrun.snd.snd
    · simpa only [if_neg hi] using (measurable_const : Measurable[F N] (fun (_ : Ω)=>(0:ℝ)))

end GramCov.FrozenTracking
