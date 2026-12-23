import LegacyPaper002.SmallMoment

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
namespace Paper002.Moment

noncomputable def differenceSum {Ω E : Type*} [AddCommMonoid E]
    (D : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E := ∑ j ∈ Finset.range n, D j ω

theorem difference_sum_increment {Ω E : Type*} [AddCommGroup E]
    (D : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    differenceSum D (n + 1) ω - differenceSum D n ω = D n ω := by
  simp only [differenceSum, Finset.sum_range_succ, add_sub_cancel_left]

theorem difference_martingale {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (D : ℕ → Ω → E)
    (hD : ∀ n, StronglyMeasurable[F (n + 1)] (D n))
    (hI : ∀ n, Integrable (D n) μ)
    (hmean : ∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0) :
    Martingale (differenceSum D) F μ := by
  have hsumI (n : ℕ) : Integrable (differenceSum D n) μ :=
    integrable_finset_sum _ (fun j _ => hI j)
  have had : Adapted F (differenceSum D) := by
    intro n
    have he : differenceSum D n = ∑ j ∈ Finset.range n, D j := by
      funext ω; simp only [differenceSum, Finset.sum_apply]
    rw [he]
    apply Finset.stronglyMeasurable_sum
    intro j hj
    exact (hD j).mono (F.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
  refine ⟨had, ?_⟩
  intro i j hij
  induction hij with
  | refl => rw [condExp_of_stronglyMeasurable (F.le i) (had i) (hsumI i)]
  | @step j hij ih =>
    have hDi : μ[D j | F i] =ᵐ[μ] fun _ => 0 := by
      have ht := condExp_condExp_of_le (μ := μ) (f := D j) (F.mono hij) (F.le j)
      have hc := condExp_congr_ae (m := F i) (hmean j)
      exact ht.symm.trans (hc.trans (by rw [MeasureTheory.condExp_const (F.le i) (0 : E)]))
    have he : differenceSum D (j + 1) = fun ω => differenceSum D j ω + D j ω := by
      funext ω; simp only [differenceSum, Finset.sum_range_succ]
    rw [he]
    filter_upwards [condExp_add (hsumI j) (hI j) (F i), ih, hDi] with ω ha hi hd
    simpa only [Pi.add_apply, hi, hd, add_zero] using ha

theorem small_difference_maximal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (D : ℕ → Ω → ℝ)
    (hD : ∀ n, Measurable[F (n + 1)] (D n)) (hI : ∀ n, Integrable (D n) μ)
    (hmean : ∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0)
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (N : ℕ) :
    positiveConditionalMoment (F 0) μ
      (fun ω => ENNReal.ofReal ((Doob.runMax (fun n ω => |differenceSum D n ω|) N ω) ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (smallConstant p) * ∑ j ∈ Finset.range N,
        positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|D j ω| ^ p)) ω := by
  have h := small_conditional_maximal hp hp2
    (difference_martingale F D (fun n => (hD n).stronglyMeasurable) hI hmean)
    (fun ω => by simp [differenceSum]) N
  simpa only [increment, difference_sum_increment] using h

theorem vector_difference_high_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ}
    (F : Filtration ℕ mΩ) (X : ℕ → Ω → Vec d)
    (hX : ∀ n, Measurable[F (n + 1)] (X n)) (hI : ∀ n, Integrable (X n) μ)
    (hmean : ∀ n, μ[X n | F n] =ᵐ[μ] fun _ => 0)
    (a : Ω → ℝ) (ha : Measurable[F 0] a)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Measurable[F n] (b n)) (hb0 : ∀ n ω, 0 ≤ b n ω)
    (hbudget : ∀ N ω, ∑ n ∈ Finset.range N, b n ω ≤ a ω)
    (p C₂ Cₛ : ℝ) (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hsecond : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (‖WithLp.toLp 2 (X n ω)‖ ^ 2)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (C₂ * b n ω))
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (‖WithLp.toLp 2 (X n ω)‖ ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (Cₛ * b n ω ^ (p / 2))) :
    positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ,
      ENNReal.ofReal (‖WithLp.toLp 2 (differenceSum X n ω)‖ ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (vectorConstant d p C₂ Cₛ * a ω ^ (p / 2)) := by
  apply vector_random_budget_high_moment hp
    (difference_martingale F X (fun n => (hX n).stronglyMeasurable) hI hmean)
    (fun ω => by simp [differenceSum]) a ha b (fun n => (hb n).mono (F.le n) le_rfl)
    hb0 hbudget C₂ Cₛ hC₂ hCₛ
  · simpa only [difference_sum_increment] using hsecond
  · simpa only [difference_sum_increment] using hhigh

end Paper002.Moment
