import LegacyPaper002.RestartInduction
import LegacyPaper002.DyadicMoment

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
namespace Paper002.Moment

noncomputable def finiteTailMaximum {Ω : Type*} (X : ℕ → Ω → ℝ) (r T : Ω → ℕ) (ω : Ω) : ℝ :=
  (Finset.range (T ω+1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    (fun t => if r ω ≤ t then X t ω else 0)

theorem finite_tail_nonnegative {Ω : Type*} (X : ℕ → Ω → ℝ) (hX : ∀ t ω, 0 ≤ X t ω)
    (r T : Ω → ℕ) (ω : Ω) : 0 ≤ finiteTailMaximum X r T ω := by
  unfold finiteTailMaximum
  apply Finset.le_sup'_of_le _ (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  split_ifs
  · exact hX 0 ω
  · exact le_rfl

theorem finite_tail_contains {Ω : Type*} (X : ℕ → Ω → ℝ) (r T : Ω → ℕ)
    (ω : Ω) (t : ℕ) (hrt : r ω ≤ t) (htT : t ≤ T ω) : X t ω ≤ finiteTailMaximum X r T ω := by
  unfold finiteTailMaximum
  have h := Finset.le_sup' (fun t => if r ω ≤ t then X t ω else 0) (Finset.mem_range.mpr (by omega : t < T ω+1))
  simpa only [if_pos hrt] using h

theorem finite_tail_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (r T : Ω → ℕ)
    (hr : Measurable r) (hT : Measurable T) : Measurable (finiteTailMaximum X r T) := by
  apply measurable_natural_selection (fun n ω => (Finset.range (n+1)).sup'
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) (fun t => if r ω ≤ t then X t ω else 0)) _ T hT
  intro n
  dsimp only
  have he : (fun ω => (Finset.range (n+1)).sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) (fun t => if r ω ≤ t then X t ω else 0)) =
      (Finset.range (n+1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
        (fun t ω => if r ω ≤ t then X t ω else 0) := by
    funext ω
    rw [Finset.sup'_apply]
  rw [he]
  apply Finset.measurable_sup'
  intro t ht
  exact (hX t).ite (measurableSet_le hr measurable_const) measurable_const

theorem finite_tail_power_bound {Ω : Type*} (X : ℕ → Ω → ℝ) (r T : Ω → ℕ)
    (p : ℝ) (hp : 0 < p) (ω : Ω) :
    ENNReal.ofReal (finiteTailMaximum X r T ω ^ p) ≤
      ⨆ n : ℕ, ENNReal.ofReal (X (r ω+n) ω ^ p) := by
  obtain ⟨t,ht,he⟩ := Finset.exists_mem_eq_sup'
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero (T ω)))
    (fun t => if r ω ≤ t then X t ω else 0)
  change ENNReal.ofReal (((Finset.range (T ω+1)).sup' _ _) ^ p) ≤ _
  rw [he]
  by_cases hrt : r ω ≤ t
  · rw [if_pos hrt]
    have heq : r ω+(t-r ω) = t := Nat.add_sub_of_le hrt
    simpa only [heq] using (le_iSup (fun n => ENNReal.ofReal (X (r ω+n) ω ^ p)) (t-r ω))
  · simp only [if_neg hrt,Real.zero_rpow hp.ne',ENNReal.ofReal_zero]
    exact bot_le

theorem finite_tail_power_le {Ω : Type*} (X : ℕ → Ω → ℝ) (r T : Ω → ℕ)
    (p : ℝ) (hp : 0 < p) (ω : Ω) (W : ℝ≥0∞)
    (h : ∀ t, t ≤ T ω → ENNReal.ofReal (X t ω ^ p) ≤ W) :
    ENNReal.ofReal (finiteTailMaximum X r T ω ^ p) ≤ W := by
  obtain ⟨t,ht,he⟩ := Finset.exists_mem_eq_sup'
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero (T ω)))
    (fun t => if r ω ≤ t then X t ω else 0)
  change ENNReal.ofReal (((Finset.range (T ω+1)).sup' _ _) ^ p) ≤ _
  rw [he]
  split_ifs
  · exact h t (by have ht' := Finset.mem_range.mp ht; omega)
  · simp only [Real.zero_rpow hp.ne',ENNReal.ofReal_zero]
    exact bot_le

end Paper002.Moment
