import Paper.TrimHistory
import Paper.ClosedHistory
import Paper.HistorySeminorm
import Paper.SourcePredictability

set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix MeasureTheory ProbabilityTheory Paper002 Paper002.Moment GramCov.GrowthState GramCov.FrozenTracking
open scoped BigOperators
namespace GramCov.LocalEnergy

def sameObservedState (p q : ℕ) (s t : Paper002.ClosedState p q) : Prop :=
  s.1=t.1 ∧ (∀i<p,s.2.1 i=t.2.1 i) ∧ (∀j<q,s.2.2 j=t.2.2 j)

noncomputable def observedInitialState (p q : ℕ) (s : Paper002.ClosedState p q) : Paper002.ClosedState p q :=
  (s.1,(fun i=>if i<p then s.2.1 i else 0,fun j=>if j<q then s.2.2 j else 0))

theorem observed_initial_state_same (p q : ℕ) (s : Paper002.ClosedState p q) :
    sameObservedState p q (observedInitialState p q s) s := by
  refine ⟨rfl,?_,?_⟩ <;> intro j hj <;> simp only [observedInitialState,if_pos hj]

theorem same_observed_regressor (p q : ℕ) (s t : Paper002.ClosedState p q)
    (h : sameObservedState p q s t) (u : ℝ) :
    Paper002.closedRegressor p q s u=Paper002.closedRegressor p q t u := by
  ext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simpa only [Paper002.closedRegressor,Fin.append_left] using h.2.1 j j.is_lt
  · refine Fin.cases ?_ (fun j=>?_) j
    · simp only [Paper002.closedRegressor,Fin.append_right,Fin.cons_zero]
    · simpa only [Paper002.closedRegressor,Fin.append_right,Fin.cons_succ] using h.2.2 j j.is_lt

theorem same_observed_input (p q : ℕ) (s t : Paper002.ClosedState p q)
    (h : sameObservedState p q s t) (r : ℝ) :
    Paper002.closedInput p q s r=Paper002.closedInput p q t r := by
  simp only [Paper002.closedInput,Paper002.closedGain,same_observed_regressor p q s t h,h.1]

theorem same_observed_phi (p q : ℕ) (s t : Paper002.ClosedState p q)
    (h : sameObservedState p q s t) (r : ℝ) :
    Paper002.closedPhi p q s r=Paper002.closedPhi p q t r := by
  unfold Paper002.closedPhi
  rw [same_observed_input p q s t h]
  exact same_observed_regressor p q s t h _

theorem same_observed_step (p q : ℕ) (truth : Vec (p+(q+1)))
    (s t : Paper002.ClosedState p q) (h : sameObservedState p q s t) (r w : ℝ) :
    sameObservedState p q (Paper002.closedStep p q truth s r w) (Paper002.closedStep p q truth t r w) := by
  have hp:=same_observed_phi p q s t h r
  have hu:=same_observed_input p q s t h r
  refine ⟨?_,?_,?_⟩
  · change (Paper002.update s.1.2 s.1.1 _ _,Paper002.informationNext s.1.2 _) =
      (Paper002.update t.1.2 t.1.1 _ _,Paper002.informationNext t.1.2 _)
    rw [hp,h.1]
  · intro i hi
    cases i with
    | zero=>change _ ⬝ᵥtruth+w=_ ⬝ᵥtruth+w;rw [hp]
    | succ i=>exact h.2.1 i (by omega)
  · intro i hi
    cases i with
    | zero=>exact hu
    | succ i=>exact h.2.2 i (by omega)

theorem observed_initial_run_same (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (N : ℕ) :
    sameObservedState p q (Paper002.closedRun p q truth (observedInitialState p q s₀) r w N)
      (Paper002.closedRun p q truth s₀ r w N) := by
  induction N with
  | zero=>exact observed_initial_state_same p q s₀
  | succ N ih=>exact same_observed_step p q truth _ _ ih (r N) (w N)

theorem observed_initial_trajectory (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (N : ℕ) :
    Paper002.closedTrajectory p q truth (observedInitialState p q s₀) r w N=
      Paper002.closedTrajectory p q truth s₀ r w N :=
  same_observed_phi p q _ _ (observed_initial_run_same p q truth s₀ r w N) (r N)

theorem observed_initial_state_measurable {Ω : Type*} [MeasurableSpace Ω]
    (p q : ℕ) (s : Ω→Paper002.ClosedState p q) (hs : Measurable s) :
    Measurable (fun ω=>observedInitialState p q (s ω)) := by
  apply hs.fst.prodMk
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro i
    by_cases hi : i<p
    · simpa only [observedInitialState,if_pos hi] using (measurable_pi_apply i).comp hs.snd.fst
    · simpa only [observedInitialState,if_neg hi] using (measurable_const : Measurable (fun _ : Ω=>(0:ℝ)))
  · apply measurable_pi_lambda
    intro j
    by_cases hj : j<q
    · simpa only [observedInitialState,if_pos hj] using (measurable_pi_apply j).comp hs.snd.snd
    · simpa only [observedInitialState,if_neg hj] using (measurable_const : Measurable (fun _ : Ω=>(0:ℝ)))

theorem observed_initial_history (p q : ℕ) (s : Paper002.ClosedState p q) :
    closedHistory p q (observedInitialState p q s)=trimHistory p q (closedHistory p q s) := by
  apply Prod.ext
  · ext i
    simp only [closedHistory,observedInitialState,trimHistory,if_pos i.is_lt]
  · ext j
    refine Fin.lastCases ?_ (fun i=>?_) j
    · simp only [closedHistory,observedInitialState,trimHistory,Fin.val_last,lt_self_iff_false,if_false,Fin.snoc_last]
    · simp only [closedHistory,observedInitialState,trimHistory,Fin.coe_castSucc,if_pos i.is_lt,Fin.snoc_castSucc,Fin.init]

theorem observed_initial_state_energy_bound (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (M : ℝ) (hM : 1≤M) :
    ∃Cinit : ℝ,0≤Cinit ∧ ∀s : Paper002.ClosedState p q,
      trueplantStateEnergy p q truth hB M (observedInitialState p q s)≤
        Cinit*‖WithLp.toLp 2 (physicalHistory p q s)‖^2 := by
  let S:=historySeminorm p q truth hB M (zero_le_one.trans hM)
  obtain ⟨C,hC,hbound⟩:=finite_history_seminorm_bound p q S
  refine ⟨C^2,sq_nonneg _,?_⟩
  intro s
  have hs : trueplantStateEnergy p q truth hB M (observedInitialState p q s)=
      (S (closedHistory p q (observedInitialState p q s)))^2:=rfl
  rw [hs,observed_initial_history]
  have hb:=pow_le_pow_left₀ (apply_nonneg S _) (hbound (trimHistory p q (closedHistory p q s))) 2
  rw [mul_pow,trimmed_history_energy] at hb
  exact hb

end GramCov.LocalEnergy
