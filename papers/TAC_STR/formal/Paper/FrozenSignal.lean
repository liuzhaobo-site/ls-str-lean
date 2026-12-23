import Paper.ClosedHistory
import LegacyPaper002.BurstSignals

set_option autoImplicit false
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak
open scoped BigOperators
namespace GramCov.FrozenTracking
open Paper002.Moment.BurstWindow

noncomputable def fixedStateRun (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ) : ℕ → Paper002.ClosedState p q
  | 0 => ((θ,1),(0,0))
  | n+1 =>
    let s:=fixedStateRun p q truth θ r w n
    ((θ,1),(Paper002.pushHistory (Paper002.closedPhi p q s (r n) ⬝ᵥtruth+w n) s.2.1,
      Paper002.pushHistory (Paper002.closedInput p q s (r n)) s.2.2))

theorem fixed_state_estimate (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ) (n : ℕ) :
    (fixedStateRun p q truth θ r w n).1.1=θ := by cases n <;> rfl

theorem fixed_state_history_step (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ) (n : ℕ) :
    closedHistory p q (fixedStateRun p q truth θ r w (n+1))=
      finiteHistoryStep p q truth θ (closedHistory p q (fixedStateRun p q truth θ r w n)) (r n) (w n) := by
  change closedHistory p q (Paper002.closedStep p q truth (fixedStateRun p q truth θ r w n) (r n) (w n))=_
  rw [closed_history_step,fixed_state_estimate]

theorem fixed_state_frozen_history (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ) (n : ℕ) :
    closedHistory p q (fixedStateRun p q truth θ r w n)=frozenHistory p q truth θ r w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fixed_state_history_step,ih,frozen_history_step]

noncomputable def fixedOutputSignal (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ) : Signal
  | Int.ofNat n => Paper002.closedPhi p q (fixedStateRun p q truth θ r w n) (r n) ⬝ᵥtruth+w n
  | Int.negSucc _ => 0

noncomputable def fixedInputSignal (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ) : Signal
  | Int.ofNat n => Paper002.closedInput p q (fixedStateRun p q truth θ r w n) (r n)
  | Int.negSucc _ => 0

theorem fixed_output_signal_history (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ) (n i : ℕ) :
    fixedOutputSignal p q truth θ r w ((n:ℤ)-(i:ℤ)-1)=(fixedStateRun p q truth θ r w n).2.1 i := by
  have hh:=history_recursion_coordinates (fun n=>(fixedStateRun p q truth θ r w n).2.1)
    (fun n=>Paper002.closedPhi p q (fixedStateRun p q truth θ r w n) (r n) ⬝ᵥtruth+w n) (fun _=>rfl) n i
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

theorem fixed_input_signal_history (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ) (n i : ℕ) :
    fixedInputSignal p q truth θ r w ((n:ℤ)-(i:ℤ)-1)=(fixedStateRun p q truth θ r w n).2.2 i := by
  have hh:=history_recursion_coordinates (fun n=>(fixedStateRun p q truth θ r w n).2.2)
    (fun n=>Paper002.closedInput p q (fixedStateRun p q truth θ r w n) (r n)) (fun _=>rfl) n i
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

theorem fixed_regressor_signal_coordinates (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ) (n : ℕ) :
    Paper002.closedPhi p q (fixedStateRun p q truth θ r w n) (r n)=Fin.append
      (fun i : Fin p=>fixedOutputSignal p q truth θ r w ((n:ℤ)-(i.val:ℤ)-1))
      (fun j : Fin (q+1)=>fixedInputSignal p q truth θ r w ((n:ℤ)-(j.val:ℤ))) := by
  ext k
  induction k using Fin.addCases with
  | left i => simp [Paper002.closedPhi,Paper002.closedRegressor,fixed_output_signal_history]
  | right j =>
    induction j using Fin.cases with
    | zero => simp [Paper002.closedPhi,Paper002.closedRegressor,fixedInputSignal]
    | succ j =>
      simp only [Paper002.closedPhi,Paper002.closedRegressor,Fin.append_right,Fin.cons_succ]
      have he : (n:ℤ)-(j.succ.val:ℤ)=(n:ℤ)-(j.val:ℤ)-1 := by simp;ring
      rw [he,fixed_input_signal_history]

theorem fixed_projection_filter_pairing (p q : ℕ) (truth θ v : Vec (p+(q+1))) (r w : ℕ → ℝ) (n : ℕ) :
    Paper002.closedPhi p q (fixedStateRun p q truth θ r w n) (r n) ⬝ᵥv=
      (polynomialFilter (impulseOutputPolynomial p q v) (fixedOutputSignal p q truth θ r w)+
        polynomialFilter (impulseInputPolynomial p q v) (fixedInputSignal p q truth θ r w)) (n:ℤ) := by
  rw [Pi.add_apply,output_polynomial_ofFn,input_polynomial_ofFn,polynomial_filter_composition,
    polynomial_filter_X,polynomial_filter_ofFn,polynomial_filter_ofFn,
    fixed_regressor_signal_coordinates,dotProduct,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have he : (n:ℤ)-(i.val:ℤ)-1=(n:ℤ)-1-(i.val:ℤ) := by ring
    rw [he]
    ring
  · apply Finset.sum_congr rfl
    intro j hj
    ring

theorem fixed_signal_plant_equation (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ) (n : ℕ) :
    polynomialFilter (1-impulseOutputPolynomial p q truth) (fixedOutputSignal p q truth θ r w) (n:ℤ)=
      polynomialFilter (impulseInputPolynomial p q truth) (fixedInputSignal p q truth θ r w) (n:ℤ)+w n := by
  have hp:=fixed_projection_filter_pairing p q truth θ truth r w n
  rw [map_sub,map_one]
  change (Paper002.closedPhi p q (fixedStateRun p q truth θ r w n) (r n) ⬝ᵥtruth+w n)-
    polynomialFilter (impulseOutputPolynomial p q truth) (fixedOutputSignal p q truth θ r w) (n:ℤ)=_
  simp only [Pi.add_apply] at hp
  linarith

theorem fixed_signal_ce_equation (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ)
    (hθ : θ (Fin.natAdd p 0)≠0) (n : ℕ) :
    polynomialFilter (impulseInputPolynomial p q θ) (fixedInputSignal p q truth θ r w) (n:ℤ)=
      r n-polynomialFilter (impulseOutputPolynomial p q θ) (fixedOutputSignal p q truth θ r w) (n:ℤ) := by
  have he:=Paper002.closed_ce p q (fixedStateRun p q truth θ r w n) (r n) (by
    simpa only [Paper002.closedGain,fixed_state_estimate] using hθ)
  rw [fixed_state_estimate,fixed_projection_filter_pairing,Pi.add_apply] at he
  linarith

theorem zero_prehistory_filter_series (P : ℝ[X]) (f : Signal) (hf : ∀j<0,f j=0) (n : ℕ) :
    polynomialFilter P f (n:ℤ)=PowerSeries.coeff n ((P : PowerSeries ℝ)*PowerSeries.mk (fun j : ℕ=>f (j:ℤ))) := by
  have he : nonnegativeHistory f=f := by
    funext j
    unfold nonnegativeHistory
    split_ifs with hj
    · rfl
    · exact (hf j (by omega)).symm
  rw [←he]
  simpa only [he] using nonnegative_history_filter P f n

theorem fixed_series_equations (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ)
    (hθ : θ (Fin.natAdd p 0)≠0) :
    let Y:=PowerSeries.mk (fun j : ℕ=>fixedOutputSignal p q truth θ r w (j:ℤ))
    let U:=PowerSeries.mk (fun j : ℕ=>fixedInputSignal p q truth θ r w (j:ℤ))
    ((1-impulseOutputPolynomial p q truth : ℝ[X]) : PowerSeries ℝ)*Y=
      (impulseInputPolynomial p q truth : PowerSeries ℝ)*U+PowerSeries.mk w ∧
    (impulseInputPolynomial p q θ : PowerSeries ℝ)*U=
      PowerSeries.mk r-(impulseOutputPolynomial p q θ : PowerSeries ℝ)*Y := by
  have hy : ∀j<0,fixedOutputSignal p q truth θ r w j=0 := by
    intro j hj
    cases j with
    | ofNat n => change (n:ℤ)<0 at hj;omega
    | negSucc n => rfl
  have hu : ∀j<0,fixedInputSignal p q truth θ r w j=0 := by
    intro j hj
    cases j with
    | ofNat n => change (n:ℤ)<0 at hj;omega
    | negSucc n => rfl
  constructor
  · ext n
    simp only [map_add,PowerSeries.coeff_mk]
    rw [←zero_prehistory_filter_series _ _ hy,←zero_prehistory_filter_series _ _ hu]
    exact fixed_signal_plant_equation p q truth θ r w n
  · ext n
    simp only [map_sub,PowerSeries.coeff_mk]
    rw [←zero_prehistory_filter_series _ _ hu,←zero_prehistory_filter_series _ _ hy]
    exact fixed_signal_ce_equation p q truth θ r w hθ n

end GramCov.FrozenTracking
