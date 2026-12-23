import Paper.BurstHistoryDecomposition
import Paper.BurstPlantSignals
import Paper.ClosedHistory
import LegacyPaper002.BurstSignals
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Real Matrix Polynomial Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FrozenTracking
open GramCov.SourceWeak Paper002.Moment.BurstWindow

-- latex/main.tex:1003-1016. The prescribed coefficients include true feedback after parameter exit.
noncomputable def varyingStateRun (p q : ℕ) (truth : Vec (p+(q+1)))
    (θ : ℕ → Vec (p+(q+1))) (s₀ : ClosedState p q) (r w : ℕ → ℝ) : ℕ → ClosedState p q
  | 0 => ((θ 0,1),s₀.2)
  | n+1 => ((θ (n+1),1),(Paper002.closedStep p q truth (varyingStateRun p q truth θ s₀ r w n) (r n) (w n)).2)

noncomputable def varyingOutputSignal (p q : ℕ) (truth : Vec (p+(q+1)))
    (θ : ℕ → Vec (p+(q+1))) (s₀ : ClosedState p q) (r w : ℕ → ℝ) : Signal
  | Int.ofNat n => Paper002.closedPhi p q (varyingStateRun p q truth θ s₀ r w n) (r n) ⬝ᵥtruth+w n
  | Int.negSucc i => (((θ 0,1),s₀.2)).2.1 i

noncomputable def varyingInputSignal (p q : ℕ) (truth : Vec (p+(q+1)))
    (θ : ℕ → Vec (p+(q+1))) (s₀ : ClosedState p q) (r w : ℕ → ℝ) : Signal
  | Int.ofNat n => Paper002.closedInput p q (varyingStateRun p q truth θ s₀ r w n) (r n)
  | Int.negSucc i => (((θ 0,1),s₀.2)).2.2 i

theorem varying_state_estimate (p q : ℕ) (truth : Vec (p+(q+1)))
    (θ : ℕ → Vec (p+(q+1))) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    (varyingStateRun p q truth θ s₀ r w n).1.1=θ n := by cases n <;> rfl

theorem varying_state_history (p q : ℕ) (truth : Vec (p+(q+1)))
    (θ : ℕ → Vec (p+(q+1))) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    closedHistory p q (varyingStateRun p q truth θ s₀ r w n)=historyRun p q truth θ (closedHistory p q s₀) r w n := by
  induction n with
  | zero =>
    apply Prod.ext <;> ext i <;> rfl
  | succ n ih =>
    change closedHistory p q (Paper002.closedStep p q truth (varyingStateRun p q truth θ s₀ r w n) (r n) (w n))=_
    rw [closed_history_step,varying_state_estimate,ih]
    rfl

theorem varying_output_signal_history (p q : ℕ) (truth : Vec (p+(q+1)))
    (θ : ℕ → Vec (p+(q+1))) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n i : ℕ) :
    varyingOutputSignal p q truth θ s₀ r w ((n:ℤ)-(i:ℤ)-1)=
      (varyingStateRun p q truth θ s₀ r w n).2.1 i := by
  have hh:=history_recursion_coordinates (fun n=>(varyingStateRun p q truth θ s₀ r w n).2.1)
    (fun n=>Paper002.closedPhi p q (varyingStateRun p q truth θ s₀ r w n) (r n) ⬝ᵥtruth+w n) (fun _=>rfl) n i
  rw [hh]
  by_cases hi : i<n
  · rw [if_pos hi]
    have he : (n:ℤ)-(i:ℤ)-1=Int.ofNat (n-1-i) := by
      change (n:ℤ)-(i:ℤ)-1=((n-1-i:ℕ):ℤ)
      omega
    rw [he]
    rfl
  · rw [if_neg hi]
    have he : (n:ℤ)-(i:ℤ)-1=Int.negSucc (i-n) := by omega
    rw [he]
    rfl

theorem varying_input_signal_history (p q : ℕ) (truth : Vec (p+(q+1)))
    (θ : ℕ → Vec (p+(q+1))) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n i : ℕ) :
    varyingInputSignal p q truth θ s₀ r w ((n:ℤ)-(i:ℤ)-1)=
      (varyingStateRun p q truth θ s₀ r w n).2.2 i := by
  have hh:=history_recursion_coordinates (fun n=>(varyingStateRun p q truth θ s₀ r w n).2.2)
    (fun n=>Paper002.closedInput p q (varyingStateRun p q truth θ s₀ r w n) (r n)) (fun _=>rfl) n i
  rw [hh]
  by_cases hi : i<n
  · rw [if_pos hi]
    have he : (n:ℤ)-(i:ℤ)-1=Int.ofNat (n-1-i) := by
      change (n:ℤ)-(i:ℤ)-1=((n-1-i:ℕ):ℤ)
      omega
    rw [he]
    rfl
  · rw [if_neg hi]
    have he : (n:ℤ)-(i:ℤ)-1=Int.negSucc (i-n) := by omega
    rw [he]
    rfl

theorem varying_regressor_signal_coordinates (p q : ℕ) (truth : Vec (p+(q+1)))
    (θ : ℕ → Vec (p+(q+1))) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    physicalSignalRegressor p q (varyingOutputSignal p q truth θ s₀ r w)
      (varyingInputSignal p q truth θ s₀ r w) n=
      finitePhi p q (θ n) (historyRun p q truth θ (closedHistory p q s₀) r w n) (r n) := by
  rw [←varying_state_history p q truth θ s₀ r w n,←varying_state_estimate p q truth θ s₀ r w n,
    ←closed_history_phi]
  ext k
  induction k using Fin.addCases with
  | left i => simp [physicalSignalRegressor,Paper002.closedPhi,Paper002.closedRegressor,varying_output_signal_history]
  | right j =>
    induction j using Fin.cases with
    | zero => simp [physicalSignalRegressor,Paper002.closedPhi,Paper002.closedRegressor,varyingInputSignal]
    | succ j =>
      simp only [physicalSignalRegressor,Paper002.closedPhi,Paper002.closedRegressor,Fin.append_right,Fin.cons_succ]
      have he : (n:ℤ)-(j.succ.val:ℤ)=(n:ℤ)-(j.val:ℤ)-1 := by simp;ring
      rw [he,varying_input_signal_history]

theorem varying_signal_plant_equation (p q : ℕ) (truth : Vec (p+(q+1)))
    (θ : ℕ → Vec (p+(q+1))) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    polynomialFilter (1-impulseOutputPolynomial p q truth) (varyingOutputSignal p q truth θ s₀ r w) (n:ℤ)=
      polynomialFilter (impulseInputPolynomial p q truth) (varyingInputSignal p q truth θ s₀ r w) (n:ℤ)+w n := by
  have hp:=plant_regressor_filter_pairing p q truth (varyingOutputSignal p q truth θ s₀ r w)
    (varyingInputSignal p q truth θ s₀ r w) n
  rw [varying_regressor_signal_coordinates,←varying_state_history p q truth θ s₀ r w n,
    ←varying_state_estimate p q truth θ s₀ r w n,←closed_history_phi] at hp
  rw [map_sub,map_one]
  change (Paper002.closedPhi p q (varyingStateRun p q truth θ s₀ r w n) (r n) ⬝ᵥtruth+w n)-
    polynomialFilter (impulseOutputPolynomial p q truth) (varyingOutputSignal p q truth θ s₀ r w) (n:ℤ)=_
  simp only [Pi.add_apply] at hp
  linarith

end GramCov.FrozenTracking
