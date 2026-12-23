import Paper.FrozenTracking

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment GramCov.GrowthState
open scoped BigOperators
namespace GramCov.FrozenTracking

noncomputable def closedHistory (p q : ℕ) (s : ClosedState p q) : FiniteHistory p q:=
  ((fun i=>s.2.1 i),(fun i=>s.2.2 i))

theorem closed_history_input (p q : ℕ) (s : ClosedState p q) (r : ℝ) :
    closedInput p q s r=finiteInput p q s.1.1 (closedHistory p q s) r := by
  unfold closedInput
  rw [closed_regressor_dot]
  simp only [closedGain,finiteInput,closedHistory,zero_mul,add_zero,sub_add_eq_sub_sub,Fin.coe_castSucc]

theorem closed_history_phi (p q : ℕ) (s : ClosedState p q) (r : ℝ) :
    closedPhi p q s r=finitePhi p q s.1.1 (closedHistory p q s) r := by
  rw [closedPhi,closedRegressor,closed_history_input]
  rfl

theorem closed_history_step (p q : ℕ) (truth : Vec (p+(q+1))) (s : ClosedState p q) (r w : ℝ) :
    closedHistory p q (closedStep p q truth s r w)=
      finiteHistoryStep p q truth s.1.1 (closedHistory p q s) r w := by
  rw [finite_step_actual]
  have hh:=history_next_coordinates truth s r w
  apply Prod.ext
  · exact hh.1.trans (by rw [closed_history_phi];rfl)
  · change (fun i : Fin (q+1)=>(closedStep p q truth s r w).2.2 i)=_
    rw [hh.2,closed_history_input]
    rfl

theorem actual_closed_history_run (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) (n : ℕ) :
    closedHistory p q (closedRun p q truth s₀ r w n)=
      historyRun p q truth (fun j=>(closedRun p q truth s₀ r w j).1.1) (closedHistory p q s₀) r w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [closedRun,closed_history_step,historyRun,ih]

theorem actual_closed_tracking_history_energy (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0) :
    ∃M δ ρ : ℝ,1≤M ∧ 0<δ ∧ 0<ρ ∧ ρ<1 ∧ ∀hM : 0≤M,
      ∀(s₀ : ClosedState p q) (r w : ℕ → ℝ) (T : ℕ),
      (∀j<T-1,closedGain p q (closedRun p q truth s₀ r w j)≠0)→
      (∀j<T-1,‖WithLp.toLp 2 ((closedRun p q truth s₀ r w j).1.1-truth)‖≤δ)→
      (∑ j ∈ Finset.range T,(historySeminorm p q truth hB M hM
        (closedHistory p q (closedRun p q truth s₀ r w j)-
          frozenHistory p q truth (closedRun p q truth s₀ r w j).1.1 r w j))^2)≤
        (historySeminorm p q truth hB M hM (closedHistory p q s₀))^2/(1-ρ)+
        (∑ j ∈ Finset.range (T-1),(historySeminorm p q truth hB M hM
          (frozenChange p q truth (fun k=>(closedRun p q truth s₀ r w k).1.1) r w j))^2)/(1-ρ)^2 := by
  obtain ⟨M,δ,ρ,hM,hδ,hρ,hρ1,henergy⟩:=actual_tracking_history_energy p q truth hB
  refine ⟨M,δ,ρ,hM,hδ,hρ,hρ1,?_⟩
  intro hM0 s₀ r w T hgain herr
  have hh:=henergy hM0 (fun j=>(closedRun p q truth s₀ r w j).1.1) (closedHistory p q s₀) r w T hgain herr
  simpa only [trackingError,←actual_closed_history_run] using hh

end GramCov.FrozenTracking
