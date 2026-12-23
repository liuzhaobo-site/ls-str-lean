import LegacyPaper002.BurstKernelPolynomial
import Paper.B2StableInverse
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak

theorem history_recursion_coordinates (h : ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (hrec : ∀ n,h (n+1)=pushHistory (a n) (h n)) (n i : ℕ) :
    h n i=if i<n then a (n-1-i) else h 0 (i-n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [hrec n]
    cases i with
    | zero => simp [pushHistory]
    | succ i =>
      rw [show pushHistory (a n) (h n) (i+1)=h n i from rfl,ih]
      simp only [Nat.succ_lt_succ_iff]
      split_ifs <;> congr 1 <;> omega

noncomputable def actualOutputSignal (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) : Signal
  | Int.ofNat n => closedTrajectory p q truth s₀ r w n ⬝ᵥtruth+w n
  | Int.negSucc j => s₀.2.1 j
noncomputable def actualInputSignal (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) : Signal
  | Int.ofNat n => closedInput p q (closedRun p q truth s₀ r w n) (r n)
  | Int.negSucc j => s₀.2.2 j
noncomputable def actualNoiseSignal (w : ℕ → ℝ) : Signal
  | Int.ofNat n => w n
  | Int.negSucc _ => 0

theorem actual_output_signal_history (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) (n i : ℕ) :
    actualOutputSignal p q truth s₀ r w ((n:ℤ)-(i:ℤ)-1)=(closedRun p q truth s₀ r w n).2.1 i := by
  have hh := history_recursion_coordinates (fun n => (closedRun p q truth s₀ r w n).2.1)
    (fun n => closedTrajectory p q truth s₀ r w n ⬝ᵥtruth+w n) (fun _ => rfl) n i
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

theorem actual_input_signal_history (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) (n i : ℕ) :
    actualInputSignal p q truth s₀ r w ((n:ℤ)-(i:ℤ)-1)=(closedRun p q truth s₀ r w n).2.2 i := by
  have hh := history_recursion_coordinates (fun n => (closedRun p q truth s₀ r w n).2.2)
    (fun n => closedInput p q (closedRun p q truth s₀ r w n) (r n)) (fun _ => rfl) n i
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

theorem actual_regressor_signal_coordinates (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) (n : ℕ) :
    closedTrajectory p q truth s₀ r w n=Fin.append
      (fun i : Fin p => actualOutputSignal p q truth s₀ r w ((n:ℤ)-(i.val:ℤ)-1))
      (fun j : Fin (q+1) => actualInputSignal p q truth s₀ r w ((n:ℤ)-(j.val:ℤ))) := by
  ext k
  induction k using Fin.addCases with
  | left i => simp [closedTrajectory,closedPhi,closedRegressor,actual_output_signal_history]
  | right j =>
    induction j using Fin.cases with
    | zero => simp [closedTrajectory,closedPhi,closedRegressor,actualInputSignal]
    | succ j =>
      simp only [closedTrajectory,closedPhi,closedRegressor,Fin.append_right,Fin.cons_succ]
      have he : (n:ℤ)-(j.succ.val:ℤ)=(n:ℤ)-(j.val:ℤ)-1 := by simp;ring
      rw [he,actual_input_signal_history]

end Paper002.Moment.BurstWindow
