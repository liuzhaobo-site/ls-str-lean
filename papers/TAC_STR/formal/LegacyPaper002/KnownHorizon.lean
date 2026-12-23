import LegacyPaper002.MomentMax

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
namespace Paper002.Moment
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

theorem stopped_scalar_martingale [IsFiniteMeasure μ] {F : Filtration ℕ mΩ}
    {f : ℕ → Ω → ℝ} (hf : Martingale f F μ) {τ : Ω → ℕ}
    (hτ : IsStoppingTime F τ) : Martingale (stoppedProcess f τ) F μ := by
  have hn := (hf.neg.submartingale.stoppedProcess hτ).neg
  have he : -(stoppedProcess (-f) τ) = stoppedProcess f τ := by
    funext n ω
    simp [stoppedProcess]
  rw [he] at hn
  have hs : Supermartingale (stoppedProcess f τ) F μ := hn
  exact martingale_iff.mpr ⟨hs, hf.submartingale.stoppedProcess hτ⟩

omit mΩ in
theorem stopped_scalar_increment (f : ℕ → Ω → ℝ) (τ : Ω → ℕ) (n : ℕ) (ω : Ω) :
    increment (stoppedProcess f τ) n ω = if n < τ ω then increment f n ω else 0 := by
  by_cases h : n < τ ω
  · simp only [increment, stoppedProcess, if_pos h,
      min_eq_left (Nat.succ_le_of_lt h), min_eq_left (Nat.le_of_lt h)]
  · have ht : τ ω ≤ n := Nat.le_of_not_gt h
    simp only [increment, stoppedProcess, if_neg h, min_eq_right ht,
      min_eq_right (ht.trans (Nat.le_succ n)), sub_self]

omit mΩ in
theorem stopped_budget_sum (b : ℕ → Ω → ℝ) (hb : ∀ n ω, 0 ≤ b n ω)
    (τ : Ω → ℕ) (N : ℕ) (ω : Ω) :
    (∑ n ∈ Finset.range N, if n < τ ω then b n ω else 0) ≤
      ∑ n ∈ Finset.range (τ ω), b n ω := by
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
  · intro n _ _
    exact hb n ω

theorem stopped_power_conditional [IsFiniteMeasure μ] {F : Filtration ℕ mΩ}
    {f : ℕ → Ω → ℝ} (hf : Martingale f F μ) {τ : Ω → ℕ}
    (hτ : IsStoppingTime F τ) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|increment (stoppedProcess f τ) n ω| ^ r)) =ᵐ[μ]
      fun ω => if n < τ ω then
        positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (|increment f n ω| ^ r)) ω else 0 := by
  have hS : MeasurableSet[F n] {ω | n < τ ω} := by
    simpa only [Set.compl_setOf, not_le] using (hτ n).compl
  have hW : Measurable[F n] (fun ω => if n < τ ω then (1 : ℝ≥0∞) else 0) :=
    measurable_const.ite hS measurable_const
  have hm : Measurable (increment f n) :=
    ((hf.stronglyMeasurable (n + 1)).measurable.mono (F.le (n + 1)) le_rfl).sub
      ((hf.stronglyMeasurable n).measurable.mono (F.le n) le_rfl)
  have he : (fun ω => ENNReal.ofReal (|increment (stoppedProcess f τ) n ω| ^ r)) =
      (fun ω => (if n < τ ω then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (|increment f n ω| ^ r)) := by
    funext ω
    rw [stopped_scalar_increment]
    by_cases h : n < τ ω <;> simp [h, Real.zero_rpow hr.ne']
  rw [he]
  have h := positive_moment_pullout (F n) μ (F.le n) _ _
    ((continuous_abs.measurable.comp hm).pow_const r).ennreal_ofReal hW
  filter_upwards [h] with ω hω
  simpa only [ite_mul, one_mul, zero_mul] using hω

omit mΩ in
theorem stopped_supremum_eq_maximum (f : ℕ → Ω → ℝ) (τ : Ω → ℕ)
    (p : ℝ) (hp : 0 ≤ p) (ω : Ω) :
    (⨆ n : ℕ, ENNReal.ofReal (|stoppedProcess f τ n ω| ^ p)) =
      ENNReal.ofReal ((Doob.runMax (fun n ω => |f n ω|) (τ ω) ω) ^ p) := by
  apply le_antisymm
  · apply iSup_le
    intro n
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow (abs_nonneg _) _ hp
    exact Finset.le_sup' (fun k => |f k ω|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right n (τ ω))))
  · obtain ⟨n, hn, he⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one (fun k => |f k ω|)
    have hnτ : n ≤ τ ω := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    change ENNReal.ofReal (((Finset.range (τ ω + 1)).sup' _ (fun k => |f k ω|)) ^ p) ≤ _
    rw [he]
    exact le_iSup_of_le n (by rw [stoppedProcess_eq_of_le hnτ])

theorem known_horizon_scalar_maximal [IsFiniteMeasure μ] {F : Filtration ℕ mΩ}
    {f : ℕ → Ω → ℝ} (hf : Martingale f F μ) (hzero : ∀ ω, f 0 ω = 0)
    (τ : Ω → ℕ) (hτ : IsStoppingTime F τ)
    (a : Ω → ℝ) (ha : Measurable[F 0] a)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Measurable[F n] (b n)) (hb0 : ∀ n ω, 0 ≤ b n ω)
    (hbudget : ∀ ω, ∑ n ∈ Finset.range (τ ω), b n ω ≤ a ω)
    (p C₂ Cₛ : ℝ) (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hsecond : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (increment f n ω ^ 2)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (C₂ * b n ω))
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|increment f n ω| ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (Cₛ * b n ω ^ (p / 2))) :
    positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal
      ((Doob.runMax (fun n ω => |f n ω|) (τ ω) ω) ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (maximalConstant p C₂ Cₛ * a ω ^ (p / 2)) := by
  let B : ℕ → Ω → ℝ := fun n ω => if n < τ ω then b n ω else 0
  have hS (n : ℕ) : MeasurableSet[F n] {ω | n < τ ω} := by
    simpa only [Set.compl_setOf, not_le] using (hτ n).compl
  have hB (n : ℕ) : Measurable (B n) := ((hb n).ite (hS n) measurable_const).mono (F.le n) le_rfl
  have hB0 (n : ℕ) (ω : Ω) : 0 ≤ B n ω := by
    dsimp [B]
    split_ifs
    · exact hb0 n ω
    · exact le_rfl
  have hBud (N : ℕ) (ω : Ω) : ∑ n ∈ Finset.range N, B n ω ≤ a ω :=
    (stopped_budget_sum b hb0 τ N ω).trans (hbudget ω)
  have hs2 (n : ℕ) : positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (increment (stoppedProcess f τ) n ω ^ 2)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (C₂ * B n ω) := by
    have he := stopped_power_conditional hf hτ 2 (by norm_num) n
    simp only [Real.rpow_two, sq_abs] at he
    filter_upwards [he, hsecond n] with ω he hs
    rw [he]
    by_cases h : n < τ ω <;> simp only [h, if_true, if_false, B, mul_zero, ENNReal.ofReal_zero] <;> first | assumption | exact le_rfl
  have hsp (n : ℕ) : positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|increment (stoppedProcess f τ) n ω| ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (Cₛ * B n ω ^ (p / 2)) := by
    filter_upwards [stopped_power_conditional hf hτ p (by linarith) n, hhigh n] with ω he hs
    rw [he]
    by_cases h : n < τ ω <;> simp only [h, if_true, if_false, B, mul_zero,
      Real.zero_rpow (by linarith : p / 2 ≠ 0), ENNReal.ofReal_zero] <;> first | assumption | exact le_rfl
  have h := conditional_random_budget_high_moment hp (stopped_scalar_martingale hf hτ)
    (fun ω => by simpa only [stoppedProcess, Nat.zero_min] using hzero ω)
    a ha B hB hB0 hBud C₂ Cₛ hC₂ hCₛ hs2 hsp
  simpa only [stopped_supremum_eq_maximum f τ p (by linarith)] using h

end Paper002.Moment
