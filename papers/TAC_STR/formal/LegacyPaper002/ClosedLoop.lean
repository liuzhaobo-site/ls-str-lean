import LegacyPaper002.ReferenceConditioning
import LegacyPaper002.StableInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace Paper002

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory

instance closedMatrixMeasurableSpace (d : ℕ) : MeasurableSpace (Mat d) :=
  inferInstanceAs (MeasurableSpace (Fin d → Fin d → ℝ))

instance closedMatrixBorelSpace (d : ℕ) : BorelSpace (Mat d) :=
  inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))

abbrev ClosedState (p q : ℕ) := (Vec (p + (q + 1)) × Mat (p + (q + 1))) ×
  ((ℕ → ℝ) × (ℕ → ℝ))

noncomputable def closedRegressor (p q : ℕ) (s : ClosedState p q) (u : ℝ) :
    Vec (p + (q + 1)) :=
  Fin.append (fun i : Fin p => s.2.1 i) (Fin.cons u (fun j : Fin q => s.2.2 j))

noncomputable def closedGain (p q : ℕ) (s : ClosedState p q) : ℝ :=
  s.1.1 (Fin.natAdd p 0)

noncomputable def closedInput (p q : ℕ) (s : ClosedState p q) (reference : ℝ) : ℝ :=
  (reference - closedRegressor p q s 0 ⬝ᵥ s.1.1) / closedGain p q s

noncomputable def closedPhi (p q : ℕ) (s : ClosedState p q) (reference : ℝ) :
    Vec (p + (q + 1)) := closedRegressor p q s (closedInput p q s reference)

noncomputable def pushHistory (x : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | j + 1 => v j

noncomputable def closedStep (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s : ClosedState p q) (reference innovation : ℝ) : ClosedState p q :=
  let φ := closedPhi p q s reference
  let y := φ ⬝ᵥ truth + innovation
  ((update s.1.2 s.1.1 φ y, informationNext s.1.2 φ),
    (pushHistory y s.2.1, pushHistory (closedInput p q s reference) s.2.2))

noncomputable def closedInitial (p q : ℕ) (estimate : Vec (p + (q + 1)))
    (P : Mat (p + (q + 1))) (yHistory uHistory : ℕ → ℝ) : ClosedState p q :=
  ((estimate, P⁻¹), (fun i => if i < p then yHistory i else 0,
    fun j => if j < q then uHistory j else 0))

noncomputable def closedRun (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (reference innovation : ℕ → ℝ) : ℕ → ClosedState p q
  | 0 => s₀
  | n + 1 => closedStep p q truth (closedRun p q truth s₀ reference innovation n)
      (reference n) (innovation n)

noncomputable def closedTrajectory (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (reference innovation : ℕ → ℝ) (n : ℕ) : Vec (p + (q + 1)) :=
  closedPhi p q (closedRun p q truth s₀ reference innovation n) (reference n)

noncomputable def closedResidual (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (reference innovation : ℕ → ℝ) (n : ℕ) : ℝ :=
  closedTrajectory p q truth s₀ reference innovation n ⬝ᵥ truth - reference n

theorem closed_regressor_dot (p q : ℕ) (s : ClosedState p q) (u : ℝ)
    (v : Vec (p + (q + 1))) :
    closedRegressor p q s u ⬝ᵥ v =
      (∑ i : Fin p, s.2.1 i * v (Fin.castAdd (q + 1) i)) +
        u * v (Fin.natAdd p 0) +
          ∑ j : Fin q, s.2.2 j * v (Fin.natAdd p j.succ) := by
  simp only [dotProduct, Fin.sum_univ_add, closedRegressor, Fin.append_left,
    Fin.append_right, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem closed_regressor_affine (p q : ℕ) (s : ClosedState p q) (u : ℝ)
    (v : Vec (p + (q + 1))) :
    closedRegressor p q s u ⬝ᵥ v = closedRegressor p q s 0 ⬝ᵥ v +
      u * v (Fin.natAdd p 0) := by
  rw [closed_regressor_dot, closed_regressor_dot]
  ring

theorem closed_ce (p q : ℕ) (s : ClosedState p q) (reference : ℝ)
    (hgain : closedGain p q s ≠ 0) :
    closedPhi p q s reference ⬝ᵥ s.1.1 = reference := by
  rw [closedPhi, closed_regressor_affine]
  change _ + ((reference - _) / closedGain p q s) * closedGain p q s = reference
  rw [div_mul_cancel₀ _ hgain]
  ring

theorem closed_output_equation (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    (closedRun p q truth s₀ r w (n + 1)).2.1 0 =
      closedTrajectory p q truth s₀ r w n ⬝ᵥ truth + w n := rfl

theorem closed_input_equation (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    (closedRun p q truth s₀ r w (n + 1)).2.2 0 =
      closedInput p q (closedRun p q truth s₀ r w n) (r n) := rfl

theorem closed_histories_shift (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n j : ℕ) :
    (closedRun p q truth s₀ r w (n + 1)).2.1 (j + 1) =
      (closedRun p q truth s₀ r w n).2.1 j ∧
    (closedRun p q truth s₀ r w (n + 1)).2.2 (j + 1) =
      (closedRun p q truth s₀ r w n).2.2 j := ⟨rfl, rfl⟩

theorem closed_information (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    (closedRun p q truth s₀ r w n).1.2 =
      information s₀.1.2 (closedTrajectory p q truth s₀ r w) n := by
  induction n with
  | zero => simp [closedRun, information]
  | succ n ih =>
    change informationNext _ _ = _
    rw [information_successor, ← ih]
    rfl

theorem closed_information_positive (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ) (n : ℕ) :
    (closedRun p q truth s₀ r w n).1.2.PosDef := by
  rw [closed_information]
  exact information_positive_all _ _ hS n

theorem closed_estimates (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    (closedRun p q truth s₀ r w n).1.1 =
      estimates s₀.1.2 (closedTrajectory p q truth s₀ r w)
        (fun j => closedTrajectory p q truth s₀ r w j ⬝ᵥ truth + w j) s₀.1.1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change update _ _ _ _ = _
    rw [estimates, ← closed_information, ← ih]
    rfl

theorem closed_normal_equation (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ) (n : ℕ) :
    (closedRun p q truth s₀ r w n).1.2 *ᵥ
      ((closedRun p q truth s₀ r w n).1.1 - truth) =
      s₀.1.2 *ᵥ (s₀.1.1 - truth) +
        ∑ j ∈ Finset.range n, w j • closedTrajectory p q truth s₀ r w j := by
  rw [closed_information, closed_estimates]
  exact normal_equation _ _ _ _ _ hS n

theorem closed_energy_identity (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ) (n : ℕ)
    (hgain : closedGain p q (closedRun p q truth s₀ r w n) ≠ 0) :
    energy (closedRun p q truth s₀ r w (n + 1)).1.2
      ((closedRun p q truth s₀ r w (n + 1)).1.1 - truth) =
    energy (closedRun p q truth s₀ r w n).1.2
      ((closedRun p q truth s₀ r w n).1.1 - truth) + w n ^ 2 -
      (closedResidual p q truth s₀ r w n + w n) ^ 2 /
        (1 + leverage (closedRun p q truth s₀ r w n).1.2 (closedTrajectory p q truth s₀ r w n)) := by
  exact rls_energy_identity _ _ _ _ _ _
    (closed_information_positive p q truth s₀ hS r w n)
    (closed_ce p q _ (r n) hgain)

theorem closed_initial_history (p q : ℕ) (estimate : Vec (p + (q + 1)))
    (P : Mat (p + (q + 1))) (hy hu : ℕ → ℝ) :
    (∀ i < p, (closedInitial p q estimate P hy hu).2.1 i = hy i) ∧
    (∀ j < q, (closedInitial p q estimate P hy hu).2.2 j = hu j) ∧
    (p = 0 → (closedInitial p q estimate P hy hu).2.1 0 = 0) := by
  simp only [closedInitial]
  exact ⟨fun _ h => if_pos h, fun _ h => if_pos h, fun h => by simp [h]⟩

theorem measurable_matrix_inverse (d : ℕ) : Measurable (fun S : Mat d => S⁻¹) := by
  have hd : Measurable (fun S : Mat d => S.det) := continuous_id.matrix_det.measurable
  have ha : Measurable (fun S : Mat d => S.adjugate) := continuous_id.matrix_adjugate.measurable
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv] using hd.inv.smul ha

theorem measurable_closed_regressor {Ω : Type*} [MeasurableSpace Ω] (p q : ℕ)
    (s : Ω → ClosedState p q) (v : Ω → ℝ) (hs : Measurable s) (hv : Measurable v) :
    Measurable (fun ω => closedRegressor p q (s ω) (v ω)) := by
  apply measurable_pi_lambda
  intro i
  induction i using Fin.addCases with
  | left i => simpa [closedRegressor] using (measurable_pi_apply (i : ℕ)).comp hs.snd.fst
  | right j =>
    induction j using Fin.cases with
    | zero => simpa [closedRegressor] using hv
    | succ j => simpa [closedRegressor] using (measurable_pi_apply (j : ℕ)).comp hs.snd.snd

theorem measurable_dot_product {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (f g : Ω → Vec d) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => f ω ⬝ᵥ g ω) := by
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)

theorem measurable_closed_input {Ω : Type*} [MeasurableSpace Ω] (p q : ℕ)
    (s : Ω → ClosedState p q) (r : Ω → ℝ) (hs : Measurable s) (hr : Measurable r) :
    Measurable (fun ω => closedInput p q (s ω) (r ω)) := by
  exact (hr.sub (measurable_dot_product _ _ _
    (measurable_closed_regressor p q s (fun _ => 0) hs measurable_const) hs.fst.fst)).div
    ((measurable_pi_apply (Fin.natAdd p 0)).comp hs.fst.fst)

theorem measurable_closed_phi {Ω : Type*} [MeasurableSpace Ω] (p q : ℕ)
    (s : Ω → ClosedState p q) (r : Ω → ℝ) (hs : Measurable s) (hr : Measurable r) :
    Measurable (fun ω => closedPhi p q (s ω) (r ω)) :=
  measurable_closed_regressor p q s _ hs (measurable_closed_input p q s r hs hr)


theorem measurable_matrix_mulVec {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (S : Ω → Mat d) (v : Ω → Vec d) (hS : Measurable S) (hv : Measurable v) :
    Measurable (fun ω => S ω *ᵥ v ω) := by
  apply measurable_pi_lambda
  intro i
  change Measurable (fun ω => ∑ j : Fin d, S ω i j * v ω j)
  exact Finset.measurable_sum Finset.univ fun j _ =>
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hS)).mul
      ((measurable_pi_apply j).comp hv)

theorem measurable_rls_update {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (S : Ω → Mat d) (v φ : Ω → Vec d) (y : Ω → ℝ)
    (hS : Measurable S) (hv : Measurable v) (hφ : Measurable φ) (hy : Measurable y) :
    Measurable (fun ω => update (S ω) (v ω) (φ ω) (y ω)) := by
  have hP := (measurable_matrix_inverse d).comp hS
  have hPφ := measurable_matrix_mulVec d _ φ hP hφ
  exact hv.add (((hy.sub (measurable_dot_product d φ v hφ hv)).div
    (measurable_const.add (measurable_dot_product d φ _ hφ hPφ))).smul hPφ)

theorem measurable_information_next {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (S : Ω → Mat d) (φ : Ω → Vec d) (hS : Measurable S) (hφ : Measurable φ) :
    Measurable (fun ω => informationNext (S ω) (φ ω)) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hS)).add
    (((measurable_pi_apply i).comp hφ).mul ((measurable_pi_apply j).comp hφ))

theorem measurable_push_history {Ω : Type*} [MeasurableSpace Ω]
    (x : Ω → ℝ) (v : Ω → ℕ → ℝ) (hx : Measurable x) (hv : Measurable v) :
    Measurable (fun ω => pushHistory (x ω) (v ω)) := by
  apply measurable_pi_lambda
  intro j
  cases j with
  | zero => exact hx
  | succ j => exact (measurable_pi_apply j).comp hv

theorem measurable_closed_step {Ω : Type*} [MeasurableSpace Ω] (p q : ℕ)
    (truth : Vec (p + (q + 1))) (s : Ω → ClosedState p q) (r w : Ω → ℝ)
    (hs : Measurable s) (hr : Measurable r) (hw : Measurable w) :
    Measurable (fun ω => closedStep p q truth (s ω) (r ω) (w ω)) := by
  have hφ := measurable_closed_phi p q s r hs hr
  have hu := measurable_closed_input p q s r hs hr
  have hy := (measurable_dot_product _ _ (fun _ => truth) hφ measurable_const).add hw
  exact ((measurable_rls_update _ _ _ _ _ hs.fst.snd hs.fst.fst hφ hy).prodMk
    (measurable_information_next _ _ _ hs.fst.snd hφ)).prodMk
    ((measurable_push_history _ _ hy hs.snd.fst).prodMk
      (measurable_push_history _ _ hu hs.snd.snd))

theorem closed_run_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω] (p q : ℕ)
    (truth : Vec (p + (q + 1))) (s₀ : ClosedState p q)
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j)) (n : ℕ) :
    Measurable[fullReferenceFiltration r w hr hw n]
      (fun ω => closedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hs := ih.mono ((fullReferenceFiltration r w hr hw).mono (Nat.le_succ n)) le_rfl
    exact @measurable_closed_step Ω (fullReferenceFiltration r w hr hw (n + 1)) p q truth _ _ _ hs
      (full_reference_measurable r w hr hw n (n + 1))
      (full_reference_innovation_measurable r w hr hw n)

theorem closed_phi_adapted {Ω : Type*} [MeasurableSpace Ω] (p q : ℕ)
    (truth : Vec (p + (q + 1))) (s₀ : ClosedState p q)
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j)) (n : ℕ) :
    Measurable[fullReferenceFiltration r w hr hw n]
      (fun ω => closedTrajectory p q truth s₀ (fun j => r j ω) (fun j => w j ω) n) :=
  @measurable_closed_phi Ω (fullReferenceFiltration r w hr hw n) p q _ _ (closed_run_adapted p q truth s₀ r w hr hw n)
    (full_reference_measurable r w hr hw n n)

theorem closed_residual_adapted {Ω : Type*} [MeasurableSpace Ω] (p q : ℕ)
    (truth : Vec (p + (q + 1))) (s₀ : ClosedState p q)
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j)) (n : ℕ) :
    Measurable[fullReferenceFiltration r w hr hw n]
      (fun ω => closedResidual p q truth s₀ (fun j => r j ω) (fun j => w j ω) n) :=
  (@measurable_dot_product Ω (fullReferenceFiltration r w hr hw n) _ _ (fun _ => truth) (closed_phi_adapted p q truth s₀ r w hr hw n)
    measurable_const).sub (full_reference_measurable r w hr hw n n)


noncomputable def closedOutput (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then (closedRun p q truth s₀ r w k.toNat).2.1 0 else s₀.2.1 (-k).toNat

noncomputable def closedControl (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then closedInput p q (closedRun p q truth s₀ r w k.toNat) (r k.toNat)
  else s₀.2.2 (-k - 1).toNat

theorem closed_output_history (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n j : ℕ) :
    (closedRun p q truth s₀ r w n).2.1 j =
      closedOutput p q truth s₀ r w ((n : ℤ) - j) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [closedOutput, closedRun]
    | succ j =>
      rw [closedOutput, if_neg (by omega)]
      change s₀.2.1 (j + 1) = s₀.2.1 _
      congr 1
  | succ n ih =>
    cases j with
    | zero =>
      rw [closedOutput, if_pos (by omega)]
      simp only [Nat.cast_zero, sub_zero, Int.toNat_natCast]
    | succ j =>
      change (closedRun p q truth s₀ r w n).2.1 j = _
      rw [ih]
      congr 1
      omega

theorem closed_input_history (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n j : ℕ) :
    (closedRun p q truth s₀ r w n).2.2 j =
      closedControl p q truth s₀ r w ((n : ℤ) - 1 - j) := by
  induction n generalizing j with
  | zero =>
    rw [closedControl, if_neg (by omega)]
    have hi : (-(0 - 1 - (j : ℤ)) - 1).toNat = j := by omega
    exact congrArg s₀.2.2 hi.symm
  | succ n ih =>
    cases j with
    | zero =>
      change closedInput p q (closedRun p q truth s₀ r w n) (r n) = _
      simp [closedControl, show (n : ℤ) + 1 - 1 = n by omega]
    | succ j =>
      change (closedRun p q truth s₀ r w n).2.2 j = _
      rw [ih]
      congr 1
      omega

theorem closed_physical_regressor (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    closedTrajectory p q truth s₀ r w n =
      Fin.append (fun i : Fin p => closedOutput p q truth s₀ r w ((n : ℤ) - i))
        (fun j : Fin (q + 1) => closedControl p q truth s₀ r w ((n : ℤ) - j)) := by
  ext i
  induction i using Fin.addCases with
  | left i => simpa [closedTrajectory, closedPhi, closedRegressor] using
      closed_output_history p q truth s₀ r w n i
  | right j =>
    induction j using Fin.cases with
    | zero => simp [closedTrajectory, closedPhi, closedRegressor, closedControl]
    | succ j =>
      simpa [closedTrajectory, closedPhi, closedRegressor,
        show (n : ℤ) - 1 - j = n - (j + 1) by omega] using
        closed_input_history p q truth s₀ r w n j

theorem closed_run_prefix (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w r' w' : ℕ → ℝ) (n : ℕ)
    (hr : ∀ j < n, r j = r' j) (hw : ∀ j < n, w j = w' j) :
    closedRun p q truth s₀ r w n = closedRun p q truth s₀ r' w' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [closedRun, closedRun, ih (fun j hj => hr j (by omega)) (fun j hj => hw j (by omega)),
      hr n (by omega), hw n (by omega)]

theorem closed_run_unique (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (s : ℕ → ClosedState p q)
    (h₀ : s 0 = s₀)
    (hstep : ∀ n, s (n + 1) = closedStep p q truth (s n) (r n) (w n)) :
    ∀ n, s n = closedRun p q truth s₀ r w n := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih => rw [hstep, ih]; rfl

theorem closed_ae_ce {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p q : ℕ)
    (truth : Vec (p + (q + 1))) (s₀ : ClosedState p q) (r w : ℕ → Ω → ℝ)
    (hdefined : ∀ᵐ ω ∂μ, ∀ n, closedGain p q
      (closedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) n) ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ n,
      closedTrajectory p q truth s₀ (fun j => r j ω) (fun j => w j ω) n ⬝ᵥ
        (closedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) n).1.1 = r n ω := by
  filter_upwards [hdefined] with ω hω
  exact fun n => closed_ce p q _ _ (hω n)

theorem closed_conditioned_paths (μ : Measure ReferenceNoisePath) [IsFiniteMeasure μ]
    (p q : ℕ) (truth : Vec (p + (q + 1))) (s₀ : ClosedState p q) :
    ∀ᵐ a ∂μ.map Prod.fst, ∀ᵐ x ∂condDistrib id Prod.fst μ a,
      ∀ n, closedRun p q truth s₀ x.1 x.2 n = closedRun p q truth s₀ a x.2 n := by
  filter_upwards [conditioned_reference_constant μ] with a ha
  filter_upwards [ha] with x hx
  rw [hx]
  exact fun _ => rfl

theorem closed_well_defined_measurable (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) :
    MeasurableSet {x : ReferenceNoisePath | ∀ n,
      closedGain p q (closedRun p q truth s₀ x.1 x.2 n) ≠ 0} := by
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro n
  have hs := (closed_run_adapted p q truth s₀ (fun j (x : ReferenceNoisePath) => x.1 j)
    (fun j x => x.2 j) (fun j => (measurable_pi_apply j).comp measurable_fst)
    (fun j => (measurable_pi_apply j).comp measurable_snd) n).mono
      ((canonicalFiltration).le n) le_rfl
  exact (measurableSet_singleton (0 : ℝ)).compl.preimage
    ((measurable_pi_apply (Fin.natAdd p 0)).comp hs.fst.fst)


noncomputable def closedTruth (p q : ℕ) (a b : ℕ → ℝ) : Vec (p + (q + 1)) :=
  Fin.append (fun i : Fin p => -a i) (fun j : Fin (q + 1) => b j)

theorem closed_initial_positive (p q : ℕ) (estimate : Vec (p + (q + 1)))
    (P : Mat (p + (q + 1))) (hP : P.PosDef) (hy hu : ℕ → ℝ) :
    (closedInitial p q estimate P hy hu).1.2.PosDef := hP.inv

theorem closed_plant (p q : ℕ) (a b : ℕ → ℝ)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    closedOutput p q (closedTruth p q a b) s₀ r w ((n : ℤ) + 1) +
      (∑ i ∈ Finset.range p, a i * closedOutput p q (closedTruth p q a b) s₀ r w ((n : ℤ) - i)) =
      (∑ j ∈ Finset.range (q + 1), b j * closedControl p q (closedTruth p q a b) s₀ r w ((n : ℤ) - j)) + w n := by
  have ho : closedOutput p q (closedTruth p q a b) s₀ r w ((n : ℤ) + 1) =
      closedTrajectory p q (closedTruth p q a b) s₀ r w n ⬝ᵥ closedTruth p q a b + w n := by
    rw [closedOutput, if_pos (by omega)]
    simpa using closed_output_equation p q (closedTruth p q a b) s₀ r w n
  rw [ho, closed_physical_regressor]
  simp only [dotProduct]
  rw [Fin.sum_univ_add (a := p) (b := q + 1)]
  simp only [closedTruth, Fin.append_left, Fin.append_right, mul_neg, Finset.sum_neg_distrib]
  simp_rw [mul_comm]
  change -(∑ i : Fin p, a i * closedOutput p q (closedTruth p q a b) s₀ r w ((n : ℤ) - (i : ℕ))) +
    (∑ j : Fin (q + 1), b j * closedControl p q (closedTruth p q a b) s₀ r w ((n : ℤ) - (j : ℕ))) + w n +
    (∑ i ∈ Finset.range p, a i * closedOutput p q (closedTruth p q a b) s₀ r w ((n : ℤ) - i)) =
    (∑ j ∈ Finset.range (q + 1), b j * closedControl p q (closedTruth p q a b) s₀ r w ((n : ℤ) - j)) + w n
  rw [Fin.sum_univ_eq_sum_range (fun i => a i *
    closedOutput p q (closedTruth p q a b) s₀ r w ((n : ℤ) - i)) p,
    Fin.sum_univ_eq_sum_range (fun j => b j *
    closedControl p q (closedTruth p q a b) s₀ r w ((n : ℤ) - j)) (q + 1)]
  ring

theorem closed_actual_history_response (p q : ℕ) (a b : ℕ → ℝ)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((inputPolynomial (q + 1) b).map Complex.ofRealHom).eval z ≠ 0) :
    let y := closedOutput p q (closedTruth p q a b) s₀ r w
    let u := closedControl p q (closedTruth p q a b) s₀ r w
    let B : PowerSeries ℝ := inputPolynomial (q + 1) b
    let F : ℕ → ℝ := fun n => positiveExtension y ((n : ℤ) + 1) +
      (∑ i ∈ Finset.range p, a i * positiveExtension y ((n : ℤ) - i)) - w n
    let h := causalConvolution (fun n => PowerSeries.coeff n B⁻¹)
      (initialCorrection p (q + 1) a b y u)
    (∀ n : ℕ, u n = PowerSeries.coeff n (B⁻¹ * PowerSeries.mk F) + h n) ∧
      Summable (fun n => |h n|) ∧ Summable (fun n => h n ^ 2) :=
  arx_finite_history_decomposition p (q + 1) a b _ _ w
    (closed_plant p q a b s₀ r w) hB

theorem closed_conditioned_well_defined {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p q : ℕ)
    (truth : Vec (p + (q + 1))) (s₀ : ClosedState p q)
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j))
    (hdefined : ∀ᵐ ω ∂μ, ∀ n, closedGain p q
      (closedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) n) ≠ 0) :
    let μp := μ.map (referenceNoisePath r w)
    ∀ᵐ a ∂μp.map Prod.fst, ∀ᵐ x ∂condDistrib id Prod.fst μp a, ∀ n,
      closedGain p q (closedRun p q truth s₀ a x.2 n) ≠ 0 := by
  let μp := μ.map (referenceNoisePath r w)
  have hp : ∀ᵐ x ∂μp, ∀ n, closedGain p q (closedRun p q truth s₀ x.1 x.2 n) ≠ 0 :=
    (ae_map_iff (reference_noise_path_measurable r w hr hw).aemeasurable
      (closed_well_defined_measurable p q truth s₀)).mpr hdefined
  have hd := disintegrate_measurable_ae μp Prod.fst measurable_fst _
    (closed_well_defined_measurable p q truth s₀) hp
  filter_upwards [hd, closed_conditioned_paths μp p q truth s₀] with a hda ha
  filter_upwards [hda, ha] with x hx heq
  intro n
  rw [← heq n]
  exact hx n


theorem closed_ce_unique (p q : ℕ) (s : ClosedState p q) (reference u : ℝ)
    (hgain : closedGain p q s ≠ 0) :
    closedRegressor p q s u ⬝ᵥ s.1.1 = reference ↔ u = closedInput p q s reference := by
  constructor
  · intro h
    change u = (reference - closedRegressor p q s 0 ⬝ᵥ s.1.1) / closedGain p q s
    apply (eq_div_iff hgain).mpr
    rw [closed_regressor_affine] at h
    change u * s.1.1 (Fin.natAdd p 0) = _
    linarith
  · rintro rfl
    exact closed_ce p q s reference hgain

theorem closed_control_coordinates (p q : ℕ) (s : ClosedState p q) (reference : ℝ) :
    closedInput p q s reference =
      (reference + (∑ i : Fin p, (-s.1.1 (Fin.castAdd (q + 1) i)) * s.2.1 i) -
        ∑ j : Fin q, s.1.1 (Fin.natAdd p j.succ) * s.2.2 j) / s.1.1 (Fin.natAdd p 0) := by
  rw [closedInput, closed_regressor_dot]
  congr 1
  simp only [neg_mul, Finset.sum_neg_distrib, zero_mul, add_zero]
  simp_rw [mul_comm]
  ring

theorem closed_initial_covariance (p q : ℕ) (estimate : Vec (p + (q + 1)))
    (P : Mat (p + (q + 1))) (hP : P.PosDef) (hy hu : ℕ → ℝ) :
    (closedInitial p q estimate P hy hu).1.2⁻¹ = P := by
  letI := hP.isUnit.invertible
  exact Matrix.inv_inv_of_invertible P

theorem closed_conditioned_model {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p q : ℕ)
    (truth : Vec (p + (q + 1))) (s₀ : ClosedState p q) (hS : s₀.1.2.PosDef)
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j)) (σ ν : ℝ)
    (hmean : ∀ n, μ[w n | fullReferenceFiltration r w hr hw n] =ᵐ[μ] (0 : Ω → ℝ))
    (hvar : ∀ n, positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
      (fun ω => ENNReal.ofReal (w n ω ^ 2)) =ᵐ[μ] fun _ => ENNReal.ofReal (σ ^ 2))
    (hmoment : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
        (fun x => ENNReal.ofReal (|w n x| ^ ν)) ω ≤ ENNReal.ofReal K)
    (hreference : ∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ j, |r j ω| ≤ K)
    (hdefined : ∀ᵐ ω ∂μ, ∀ n, closedGain p q
      (closedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) n) ≠ 0) :
    let μp := μ.map (referenceNoisePath r w)
    ∀ᵐ a ∂μp.map Prod.fst,
      (∃ M : ℕ, ∀ j, |a j| ≤ (M : ℝ)) ∧
      IndepFun (fun x : ReferenceNoisePath => x.1) (fun x => x.2) (condDistrib id Prod.fst μp a) ∧
      (∀ᵐ x ∂condDistrib id Prod.fst μp a,
        (∀ n, closedGain p q (closedRun p q truth s₀ a x.2 n) ≠ 0 ∧
          closedTrajectory p q truth s₀ a x.2 n ⬝ᵥ (closedRun p q truth s₀ a x.2 n).1.1 = a n ∧
          (closedRun p q truth s₀ a x.2 n).1.2.PosDef) ∧
        (∃ K : ℝ, 0 ≤ K ∧ ∀ n,
          (∫ z, z ∂pastNoiseLaw (condDistrib id Prod.fst μp a) n x) = 0 ∧
          (∫⁻ z, ENNReal.ofReal (|z| ^ (2 : ℝ)) ∂pastNoiseLaw (condDistrib id Prod.fst μp a) n x) = ENNReal.ofReal (σ ^ 2) ∧
          (∫⁻ z, ENNReal.ofReal (|z| ^ ν) ∂pastNoiseLaw (condDistrib id Prod.fst μp a) n x) ≤ ENNReal.ofReal K)) := by
  have hn := guo_reference_noise_bridge μ r w hr hw σ ν hmean hvar hmoment hreference
  have hg := closed_conditioned_well_defined μ p q truth s₀ r w hr hw hdefined
  filter_upwards [hn, hg] with a ha hga
  refine ⟨ha.1, ha.2.1, ?_⟩
  filter_upwards [ha.2.2, hga] with x hx hgx
  exact ⟨fun n => ⟨hgx n, closed_ce p q _ _ (hgx n),
    closed_information_positive p q truth s₀ hS a x.2 n⟩, hx⟩

end Paper002
