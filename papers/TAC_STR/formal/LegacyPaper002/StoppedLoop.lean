import LegacyPaper002.NoiseReplacement

set_option autoImplicit false

namespace Paper002

open Matrix MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal ProbabilityTheory

noncomputable def controlledStep (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s : ClosedState p q) (u innovation : ℝ) : ClosedState p q :=
  let φ := closedRegressor p q s u
  let y := φ ⬝ᵥ truth + innovation
  ((update s.1.2 s.1.1 φ y, informationNext s.1.2 φ),
    (pushHistory y s.2.1, pushHistory u s.2.2))

noncomputable def trueInput (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s : ClosedState p q) (r : ℝ) : ℝ :=
  closedInput p q ((truth, s.1.2), s.2) r

noncomputable def stoppedRun (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) : ℕ → ClosedState p q × Bool
  | 0 => (s₀, false)
  | n + 1 =>
    let prev := stoppedRun p q truth s₀ r w M bad n
    let stop := prev.2 || (decide (M ≤ n) && bad n prev.1)
    let u := if stop then trueInput p q truth prev.1 (r n) else closedInput p q prev.1 (r n)
    (controlledStep p q truth prev.1 u (w n), stop)

noncomputable def stoppedPhi (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) (n : ℕ) : Vec (p + (q + 1)) :=
  let prev := stoppedRun p q truth s₀ r w M bad n
  let stop := prev.2 || (decide (M ≤ n) && bad n prev.1)
  closedRegressor p q prev.1
    (if stop then trueInput p q truth prev.1 (r n) else closedInput p q prev.1 (r n))

theorem controlled_step_ce (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s : ClosedState p q) (r w : ℝ) :
    controlledStep p q truth s (closedInput p q s r) w = closedStep p q truth s r w := rfl

theorem true_input_ce (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s : ClosedState p q) (r : ℝ) (hgain : truth (Fin.natAdd p 0) ≠ 0) :
    closedRegressor p q s (trueInput p q truth s r) ⬝ᵥ truth = r := by
  exact closed_ce p q ((truth, s.1.2), s.2) r hgain

theorem stopped_flag_permanent (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) (n k : ℕ) (hn : n ≤ k)
    (hs : (stoppedRun p q truth s₀ r w M bad n).2 = true) :
    (stoppedRun p q truth s₀ r w M bad k).2 = true := by
  induction k, hn using Nat.le_induction with
  | base => exact hs
  | succ k _ ih => simp only [stoppedRun, ih, Bool.true_or]

theorem stopped_no_exit_prefix (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) (n : ℕ)
    (hgood : ∀ j < n, M ≤ j → bad j (closedRun p q truth s₀ r w j) = false) :
    stoppedRun p q truth s₀ r w M bad n = (closedRun p q truth s₀ r w n, false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi := ih (fun j hj => hgood j (hj.trans (Nat.lt_succ_self n)))
    have hg : (decide (M ≤ n) && bad n (closedRun p q truth s₀ r w n)) = false := by
      by_cases hM : M ≤ n <;> simp [hM, hgood n (Nat.lt_succ_self n)]
    simp only [stoppedRun, hi, Bool.false_or, hg, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem stopped_agrees_before_start (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (M n : ℕ)
    (bad : ℕ → ClosedState p q → Bool) (hn : n ≤ M) :
    stoppedRun p q truth s₀ r w M bad n = (closedRun p q truth s₀ r w n, false) := by
  apply stopped_no_exit_prefix
  intro j hj hM
  omega

theorem stopped_no_exit_from_stopped_prefix (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) (n : ℕ)
    (hgood : ∀ j < n, M ≤ j → bad j (stoppedRun p q truth s₀ r w M bad j).1 = false) :
    stoppedRun p q truth s₀ r w M bad n = (closedRun p q truth s₀ r w n, false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi := ih (fun j hj => hgood j (hj.trans (Nat.lt_succ_self n)))
    have hg : (decide (M ≤ n) && bad n (closedRun p q truth s₀ r w n)) = false := by
      by_cases hM : M ≤ n
      · simpa only [hM, decide_true, Bool.true_and, hi] using hgood n (Nat.lt_succ_self n) hM
      · simp [hM]
    simp only [stoppedRun, hi, Bool.false_or, hg, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem stopped_capture_equivalence (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) :
    (∀ n, M ≤ n → bad n (stoppedRun p q truth s₀ r w M bad n).1 = false) ↔
      (∀ n, M ≤ n → bad n (closedRun p q truth s₀ r w n) = false) := by
  constructor
  · intro h n hn
    simpa only [stopped_no_exit_from_stopped_prefix p q truth s₀ r w M bad n
      (fun j _ hj => h j hj)] using h n hn
  · intro h n hn
    simpa only [stopped_no_exit_prefix p q truth s₀ r w M bad n
      (fun j _ hj => h j hj)] using h n hn

theorem stopped_phi_on_capture (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool)
    (hgood : ∀ j, M ≤ j → bad j (stoppedRun p q truth s₀ r w M bad j).1 = false)
    (n : ℕ) : stoppedPhi p q truth s₀ r w M bad n = closedTrajectory p q truth s₀ r w n := by
  have hi := stopped_no_exit_from_stopped_prefix p q truth s₀ r w M bad n
    (fun j _ hj => hgood j hj)
  have hg : (decide (M ≤ n) && bad n (closedRun p q truth s₀ r w n)) = false := by
    by_cases hM : M ≤ n
    · simpa only [hM, decide_true, Bool.true_and, hi] using hgood n hM
    · simp [hM]
  simp only [stoppedPhi, hi, Bool.false_or, hg, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem stopped_information (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) (n : ℕ) :
    (stoppedRun p q truth s₀ r w M bad n).1.1.2 =
      information s₀.1.2 (stoppedPhi p q truth s₀ r w M bad) n := by
  induction n with
  | zero => simp [stoppedRun, information]
  | succ n ih =>
    change informationNext _ _ = _
    rw [information_successor, ← ih]
    rfl

theorem stopped_information_positive (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) (n : ℕ) :
    (stoppedRun p q truth s₀ r w M bad n).1.1.2.PosDef := by
  rw [stopped_information]
  exact information_positive_all _ _ hS n

theorem stopped_output_equation (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) (n : ℕ) :
    (stoppedRun p q truth s₀ r w M bad (n + 1)).1.2.1 0 =
      stoppedPhi p q truth s₀ r w M bad n ⬝ᵥ truth + w n := rfl

theorem stopped_true_tracking (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) (n : ℕ)
    (hstop : (stoppedRun p q truth s₀ r w M bad (n + 1)).2 = true)
    (hgain : truth (Fin.natAdd p 0) ≠ 0) :
    (stoppedRun p q truth s₀ r w M bad (n + 1)).1.2.1 0 - r n = w n := by
  rw [stopped_output_equation]
  have hu : stoppedPhi p q truth s₀ r w M bad n ⬝ᵥ truth = r n := by
    unfold stoppedPhi
    change (_ || _) = true at hstop
    simp only [hstop, ↓reduceIte]
    exact true_input_ce p q truth _ _ hgain
  rw [hu]
  ring

theorem measurable_controlled_step {Ω : Type*} [MeasurableSpace Ω] (p q : ℕ)
    (truth : Vec (p + (q + 1))) (s : Ω → ClosedState p q) (u w : Ω → ℝ)
    (hs : Measurable s) (hu : Measurable u) (hw : Measurable w) :
    Measurable (fun ω => controlledStep p q truth (s ω) (u ω) (w ω)) := by
  have hφ := measurable_closed_regressor p q s u hs hu
  have hy := (measurable_dot_product _ _ (fun _ => truth) hφ measurable_const).add hw
  exact ((measurable_rls_update _ _ _ _ _ hs.fst.snd hs.fst.fst hφ hy).prodMk
    (measurable_information_next _ _ _ hs.fst.snd hφ)).prodMk
    ((measurable_push_history _ _ hy hs.snd.fst).prodMk
      (measurable_push_history _ _ hu hs.snd.snd))

theorem measurable_true_input {Ω : Type*} [MeasurableSpace Ω] (p q : ℕ)
    (truth : Vec (p + (q + 1))) (s : Ω → ClosedState p q) (r : Ω → ℝ)
    (hs : Measurable s) (hr : Measurable r) :
    Measurable (fun ω => trueInput p q truth (s ω) (r ω)) := by
  exact measurable_closed_input p q _ r
    ((measurable_const.prodMk hs.fst.snd).prodMk hs.snd) hr

theorem measurable_bool_or {Ω : Type*} [MeasurableSpace Ω] (a b : Ω → Bool)
    (ha : Measurable a) (hb : Measurable b) : Measurable (fun ω => a ω || b ω) := by
  exact (measurable_of_countable (fun z : Bool × Bool => z.1 || z.2)).comp (ha.prodMk hb)

theorem measurable_bool_and {Ω : Type*} [MeasurableSpace Ω] (a b : Ω → Bool)
    (ha : Measurable a) (hb : Measurable b) : Measurable (fun ω => a ω && b ω) := by
  exact (measurable_of_countable (fun z : Bool × Bool => z.1 && z.2)).comp (ha.prodMk hb)

theorem stopped_run_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω] (F : Filtration ℕ mΩ)
    (p q : ℕ) (truth : Vec (p + (q + 1))) (s₀ : ClosedState p q)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n, Measurable[F n] (r n))
    (hw : ∀ n, Measurable[F (n + 1)] (w n)) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) (hbad : ∀ n, Measurable (bad n)) (n : ℕ) :
    Measurable[F n] (fun ω => stoppedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) M bad n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let prev := fun ω => stoppedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) M bad n
    let stop := fun ω => (prev ω).2 || (decide (M ≤ n) && bad n (prev ω).1)
    have hb : Measurable[F n] stop := @measurable_bool_or Ω (F n) _ _ ih.snd
      (@measurable_bool_and Ω (F n) _ _ measurable_const ((hbad n).comp ih.fst))
    have hset : MeasurableSet[F n] {ω | stop ω = true} :=
      hb (measurableSet_singleton true)
    have hu : Measurable[F n] (fun ω => if stop ω then
        trueInput p q truth (prev ω).1 (r n ω) else closedInput p q (prev ω).1 (r n ω)) :=
      (@measurable_true_input Ω (F n) p q truth _ _ ih.fst (hr n)).ite hset
        (@measurable_closed_input Ω (F n) p q _ _ ih.fst (hr n))
    exact (@measurable_controlled_step Ω (F (n + 1)) p q truth _ _ _
      (ih.fst.mono (F.mono (Nat.le_succ n)) le_rfl)
      (hu.mono (F.mono (Nat.le_succ n)) le_rfl) (hw n)).prodMk
      (hb.mono (F.mono (Nat.le_succ n)) le_rfl)

noncomputable def parameterExit (p q : ℕ) (truth : Vec (p + (q + 1)))
    (δ : ℝ) : ℕ → ClosedState p q → Bool :=
  fun _ s => @decide (δ ^ 2 ≤ coordinateSquare (s.1.1 - truth)) (Classical.propDecidable _)

theorem measurable_parameter_exit (p q : ℕ) (truth : Vec (p + (q + 1))) (δ : ℝ) (n : ℕ) :
    Measurable (parameterExit p q truth δ n) := by
  have hnorm : Measurable (fun s : ClosedState p q => coordinateSquare (s.1.1 - truth)) := by
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp measurable_fst.fst).sub measurable_const).pow_const 2
  have hset : MeasurableSet {s : ClosedState p q | δ ^ 2 ≤ coordinateSquare (s.1.1 - truth)} :=
    measurableSet_le measurable_const hnorm
  have hfun : parameterExit p q truth δ n = (fun s =>
      if δ ^ 2 ≤ coordinateSquare (s.1.1 - truth) then true else false) := by
    funext s
    by_cases h : δ ^ 2 ≤ coordinateSquare (s.1.1 - truth) <;> simp [parameterExit, h]
  rw [hfun]
  exact measurable_const.ite hset measurable_const

theorem parameter_exit_euclidean (p q : ℕ) (truth : Vec (p + (q + 1)))
    (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) (s : ClosedState p q) :
    parameterExit p q truth δ n s = false ↔ ‖WithLp.toLp 2 (s.1.1 - truth)‖ < δ := by
  simp only [parameterExit, decide_eq_false_iff_not, not_le, coordinate_square_euclidean]
  exact (sq_lt_sq₀ (norm_nonneg _) hδ)

theorem stopped_capture_performance (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool)
    (hgood : ∀ j, M ≤ j → bad j (stoppedRun p q truth s₀ r w M bad j).1 = false)
    (hr : (fun n => regressorEnergy (stoppedPhi p q truth s₀ r w M bad) n) =O[atTop]
      (fun n => (n : ℝ)))
    (hR : (fun n => ∑ j ∈ Finset.range n,
      (stoppedPhi p q truth s₀ r w M bad j ⬝ᵥ truth - r j) ^ 2) =o[atTop]
      (fun n => (n : ℝ))) :
    ¬ () ∈ closedFailure p q truth s₀ (fun j (_ : Unit) => r j) (fun j _ => w j) := by
  have hφ : stoppedPhi p q truth s₀ r w M bad = closedTrajectory p q truth s₀ r w :=
    funext (stopped_phi_on_capture p q truth s₀ r w M bad hgood)
  rw [hφ] at hr hR
  exact not_not.mpr ⟨hr, hR⟩

theorem stopped_phi_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω] (F : Filtration ℕ mΩ)
    (p q : ℕ) (truth : Vec (p + (q + 1))) (s₀ : ClosedState p q)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n, Measurable[F n] (r n))
    (hw : ∀ n, Measurable[F (n + 1)] (w n)) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) (hbad : ∀ n, Measurable (bad n)) (n : ℕ) :
    Measurable[F n] (fun ω => stoppedPhi p q truth s₀ (fun j => r j ω) (fun j => w j ω) M bad n) := by
  let prev := fun ω => stoppedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) M bad n
  let stop := fun ω => (prev ω).2 || (decide (M ≤ n) && bad n (prev ω).1)
  have hp := stopped_run_adapted F p q truth s₀ r w hr hw M bad hbad n
  have hb : Measurable[F n] stop := @measurable_bool_or Ω (F n) _ _ hp.snd
    (@measurable_bool_and Ω (F n) _ _ measurable_const ((hbad n).comp hp.fst))
  have hset : MeasurableSet[F n] {ω | stop ω = true} := hb (measurableSet_singleton true)
  exact @measurable_closed_regressor Ω (F n) p q _ _ hp.fst
    ((@measurable_true_input Ω (F n) p q truth _ _ hp.fst (hr n)).ite hset
      (@measurable_closed_input Ω (F n) p q _ _ hp.fst (hr n)))

noncomputable def stoppedSuccess {Ω : Type*} (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → Ω → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) : Set Ω :=
  {ω | (∀ j, M ≤ j → bad j
      (stoppedRun p q truth s₀ (fun k => r k ω) (fun k => w k ω) M bad j).1 = false) ∧
    (fun n => regressorEnergy
      (stoppedPhi p q truth s₀ (fun k => r k ω) (fun k => w k ω) M bad) n) =O[atTop]
      (fun n => (n : ℝ)) ∧
    (fun n => ∑ j ∈ Finset.range n,
      (stoppedPhi p q truth s₀ (fun k => r k ω) (fun k => w k ω) M bad j ⬝ᵥ truth - r j ω) ^ 2)
      =o[atTop] (fun n => (n : ℝ))}

theorem stopped_success_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p + (q + 1))) (s₀ : ClosedState p q)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n, Measurable[F n] (r n))
    (hw : ∀ n, Measurable[F (n + 1)] (w n)) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) (hbad : ∀ n, Measurable (bad n)) :
    MeasurableSet (stoppedSuccess p q truth s₀ r w M bad) := by
  have hp (n : ℕ) := (stopped_run_adapted F p q truth s₀ r w hr hw M bad hbad n).mono
    (F.le n) le_rfl
  have hφ (n : ℕ) := (stopped_phi_adapted F p q truth s₀ r w hr hw M bad hbad n).mono
    (F.le n) le_rfl
  have hε (n : ℕ) := (measurable_dot_product _ _ (fun _ => truth) (hφ n) measurable_const).sub
    ((hr n).mono (F.le n) le_rfl)
  have he (n : ℕ) : Measurable (fun ω => regressorEnergy
      (stoppedPhi p q truth s₀ (fun k => r k ω) (fun k => w k ω) M bad) n) := by
    apply measurable_const.add
    exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp (hφ j)).pow_const 2)
  have hR (n : ℕ) : Measurable (fun ω => ∑ j ∈ Finset.range n,
      (stoppedPhi p q truth s₀ (fun k => r k ω) (fun k => w k ω) M bad j ⬝ᵥ truth - r j ω) ^ 2) :=
    Finset.measurable_sum _ fun j _ => (hε j).pow_const 2
  have hg : MeasurableSet {ω | ∀ j, M ≤ j → bad j
      (stoppedRun p q truth s₀ (fun k => r k ω) (fun k => w k ω) M bad j).1 = false} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      ((hbad j).comp (hp j).fst) (measurableSet_singleton false)
  exact hg.inter ((measurable_bigO_nat _ he).inter
    (measurable_littleO_nat _ hR (fun _ => by simp)))

theorem stopped_success_subset (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) {Ω : Type*} (r w : ℕ → Ω → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) :
    stoppedSuccess p q truth s₀ r w M bad ⊆ (closedFailure p q truth s₀ r w)ᶜ := by
  intro ω hω
  exact stopped_capture_performance p q truth s₀ _ _ M bad hω.1 hω.2.1 hω.2.2

theorem stopped_replacement_success_transfer {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (r w : ℕ → Ω → ℝ)
    (s : ℝ) (M : ℕ) (m : ℝ≥0∞) (ω : Ω)
    (hD : ∀ j, positiveConditionalMoment (F j) μ
      (fun x => ENNReal.ofReal (|w j x| ^ s)) ω ≤ m)
    (ξ : ℕ → ℝ) (p q : ℕ) (truth : Vec (p + (q + 1))) (s₀ : ClosedState p q)
    (bad : ℕ → ClosedState p q → Bool)
    (hcap : (ω, ξ) ∈ stoppedSuccess p q truth s₀
      (fun j z => r j z.1) (continuedNoise μ F w s M m) M bad) :
    ω ∉ closedFailure p q truth s₀ r w := by
  have hn := stopped_success_subset p q truth s₀ _ _ M bad hcap
  intro hf
  exact hn ((continued_noise_failure_equivalence μ F w r s M m ω hD ξ p q truth s₀).mpr hf)

theorem continued_stopped_failure_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r w : ℕ → Ω → ℝ)
    (hr : ∀ n, Measurable (r n)) (hw : ∀ n, Measurable (w n))
    (σ s : ℝ) (M : ℕ) (m : ℝ≥0∞) (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (bad : ℕ → ClosedState p q → Bool) (hbad : ∀ n, Measurable (bad n)) :
    let F := fullReferenceFiltration r w hr hw
    letI := sign_path_probability σ
    let ρ := μ.prod (signPathMeasure σ)
    let H := productFiltration F signFiltration
    let D := {ω | ∀ j, positiveConditionalMoment (F j) μ
      (fun x => ENNReal.ofReal (|w j x| ^ s)) ω ≤ m}
    let C := stoppedSuccess p q truth s₀ (fun j z => r j z.1) (continuedNoise μ F w s M m) M bad
    (fun z => (μ[(closedFailure p q truth s₀ r w ∩ D).indicator (fun _ => (1 : ℝ)) | F M]) z.1)
      ≤ᵐ[ρ] fun z => 1 - (ρ[C.indicator (fun _ => (1 : ℝ)) | H M]) z := by
  let F := fullReferenceFiltration r w hr hw
  letI := sign_path_probability σ
  let ρ := μ.prod (signPathMeasure σ)
  let H := productFiltration F signFiltration
  let r' : ℕ → Ω × (ℕ → ℝ) → ℝ := fun j z => r j z.1
  let w' := continuedNoise μ F w s M m
  let C := stoppedSuccess p q truth s₀ r' w' M bad
  let B := (closedFailure p q truth s₀ r' w')ᶜ
  have hr' (n : ℕ) : Measurable[H n] (r' n) :=
    (full_reference_measurable r w hr hw n n).comp measurable_fst
  have hw' (n : ℕ) : Measurable[H (n + 1)] (w' n) := continued_noise_adapted μ F w
    (fun j => full_reference_innovation_measurable r w hr hw j) s M m n
  have hCm : MeasurableSet C := stopped_success_measurable H p q truth s₀ r' w' hr' hw' M bad hbad
  let hwr := fun n => (hw' n).mono (H.le (n + 1)) le_rfl
  let hrr := fun n => (hr' n).mono (H.le n) le_rfl
  let J := fullReferenceFiltration r' w' hrr hwr
  have hBm : MeasurableSet B :=
    ((iSup_le fun j => J.le j) _ (closed_failure_measurable p q truth s₀ r' w' hrr hwr)).compl
  have hCB : C ⊆ B := stopped_success_subset p q truth s₀ r' w' M bad
  have hmono := condExp_mono (μ := ρ) (m := H M)
    ((integrable_const (1 : ℝ)).indicator hCm) ((integrable_const (1 : ℝ)).indicator hBm)
    (Eventually.of_forall fun z => Set.indicator_le_indicator_of_subset hCB zero_le_one z)
  filter_upwards [continued_conditional_failure_bound μ r w hr hw σ s M m p q truth s₀, hmono]
    with z hb hm
  linarith

end Paper002
