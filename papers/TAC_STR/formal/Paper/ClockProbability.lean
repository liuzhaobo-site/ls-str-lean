import Paper.ClockBudget

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.PredictableClock

theorem clock_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (u : ℕ → Ω → ℝ) (hu : ∀ j, Measurable[F j] (u j)) (n : ℕ) :
    Measurable[F n] (fun ω => clock (fun j => u j ω) (n + 1)) := by
  exact Finset.measurable_sum _ fun j hj =>
    (hu j).mono (F.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) le_rfl

theorem normalized_predictable_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (u D : ℕ → Ω → ℝ) (hu : ∀ n, Measurable[F n] (u n)) (hu0 : ∀ n ω, 0 ≤ u n ω)
    (hD : ∀ n, Measurable[F (n + 1)] (D n)) (hI : ∀ n, Integrable (D n) μ)
    (hmean : ∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0)
    (p a C : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (ha : 0 < a) (hC : 0 ≤ C)
    (hmom : ∀ n, positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (|D n ω| ^ p))
      ≤ᵐ[μ] fun ω => ENNReal.ofReal (C * u n ω)) :
    positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ,
      ENNReal.ofReal (|∑ j ∈ Finset.range n, D j ω / (a + clock (fun k => u k ω) (j + 1))| ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal (smallConstant p * C * a ^ (1 - p) / (p - 1)) := by
  let A : ℕ → Ω → ℝ := fun n ω => a + clock (fun k => u k ω) (n + 1)
  let X : ℕ → Ω → ℝ := fun n ω => D n ω / A n ω
  have hApos (n : ℕ) (ω : Ω) : 0 < A n ω :=
    add_pos_of_pos_of_nonneg ha (clock_nonnegative _ (fun k => hu0 k ω) _)
  have hA (n : ℕ) : Measurable[F n] (A n) := measurable_const.add (clock_predictable F u hu n)
  have hX (n : ℕ) : Measurable[F (n + 1)] (X n) :=
    (hD n).div ((hA n).mono (F.mono (Nat.le_succ n)) le_rfl)
  have heX (n : ℕ) : X n = fun ω => (A n ω)⁻¹ * D n ω := by
    funext ω
    simp only [X, div_eq_mul_inv, mul_comm]
  have hXI (n : ℕ) : Integrable (X n) μ := by
    rw [heX]
    apply (hI n).bdd_mul (((hA n).mono (F.le n) le_rfl).inv.aestronglyMeasurable)
    refine ⟨a⁻¹, fun ω => ?_⟩
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hApos n ω))]
    apply (inv_le_inv₀ (hApos n ω) ha).mpr
    exact le_add_of_nonneg_right (clock_nonnegative _ (fun k => hu0 k ω) _)
  have hXm (n : ℕ) : μ[X n | F n] =ᵐ[μ] fun _ => 0 := by
    rw [heX]
    have hi : Integrable (fun ω => (A n ω)⁻¹ * D n ω) μ := by simpa only [← heX n] using hXI n
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hA n).inv.stronglyMeasurable hi (hI n), hmean n]
      with ω he hz
    simpa only [Pi.mul_apply, hz, mul_zero] using he
  let Y : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (|X n ω| ^ p)
  let V : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (C * u n ω * (A n ω) ^ (-p))
  have hY (n : ℕ) : Measurable (Y n) :=
    ((continuous_abs.measurable.comp ((hX n).mono (F.le (n + 1)) le_rfl)).pow_const p).ennreal_ofReal
  have hV (n : ℕ) : Measurable[F n] (V n) :=
    ((measurable_const.mul (hu n)).mul ((hA n).pow_const (-p))).ennreal_ofReal
  have hfactor (n : ℕ) : Y n = fun ω => ENNReal.ofReal ((A n ω) ^ (-p)) *
      ENNReal.ofReal (|D n ω| ^ p) := by
    funext ω
    change ENNReal.ofReal (|X n ω| ^ p) = _
    rw [congrFun (heX n) ω, abs_mul, abs_of_pos (inv_pos.mpr (hApos n ω)),
      Real.mul_rpow (inv_nonneg.mpr (hApos n ω).le) (abs_nonneg _),
      Real.inv_rpow (hApos n ω).le, ← Real.rpow_neg (hApos n ω).le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (hApos n ω).le _)]
  have hce (n : ℕ) : positiveConditionalMoment (F n) μ (Y n) ≤ᵐ[μ] V n := by
    have he := positive_moment_pullout (F n) μ (F.le n) _
      (fun ω => ENNReal.ofReal ((A n ω) ^ (-p)))
      ((continuous_abs.measurable.comp ((hD n).mono (F.le (n + 1)) le_rfl)).pow_const p).ennreal_ofReal
      ((hA n).pow_const (-p)).ennreal_ofReal
    rw [hfactor]
    filter_upwards [he, hmom n] with ω he hb
    simp only [Function.comp_apply] at he
    rw [he]
    apply (mul_le_mul_left' hb _).trans_eq
    change ENNReal.ofReal ((A n ω) ^ (-p)) * ENNReal.ofReal (C * u n ω) =
      ENNReal.ofReal (C * u n ω * (A n ω) ^ (-p))
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hApos n ω).le _)]
    congr 1
    ring
  let B := C * a ^ (1 - p) / (p - 1)
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hC (Real.rpow_nonneg ha.le _)) (by linarith)
  have hbudget (N : ℕ) (ω : Ω) : ∑ j ∈ Finset.range N, V j ω ≤ ENNReal.ofReal B := by
    calc
      _ = ENNReal.ofReal (C * ∑ j ∈ Finset.range N, u j ω * (A j ω) ^ (-p)) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
        · apply Finset.sum_congr rfl
          intro j _
          dsimp only [V]
          congr 1
          ring
        · intro j _; exact mul_nonneg hC (mul_nonneg (hu0 j ω) (Real.rpow_nonneg (hApos j ω).le _))
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (by
        have hb := mul_le_mul_of_nonneg_left
          (predictable_clock_power_budget (fun j => u j ω) (fun j => hu0 j ω) a p ha hp N) hC
        simpa only [B, A, mul_div_assoc] using hb)
  have hinit (N : ℕ) : (fun ω => ∑ j ∈ Finset.range N, positiveConditionalMoment (F 0) μ (Y j) ω)
      ≤ᵐ[μ] fun _ => ENNReal.ofReal B := initial_moment_sum_budget μ F Y V hY hV _ hce hbudget N
  have h := GramCov.LinearMartingale.small_difference_supremum_bound F X hX hXI hXm p hp hp2
    (ENNReal.ofReal B) hinit
  simpa only [differenceSum, X, A, ← ENNReal.ofReal_mul (small_constant_pos hp).le, B, mul_div_assoc,
    mul_assoc] using h

theorem predictable_clock_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (u D : ℕ → Ω → ℝ) (hu : ∀ n, Measurable[F n] (u n)) (hu0 : ∀ n ω, 0 ≤ u n ω)
    (hD : ∀ n, Measurable[F (n + 1)] (D n)) (hI : ∀ n, Integrable (D n) μ)
    (hmean : ∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0)
    (p a C δ : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (ha : 0 < a) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hmom : ∀ n, positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (|D n ω| ^ p))
      ≤ᵐ[μ] fun ω => ENNReal.ofReal (C * u n ω)) :
    μ[({ω | ∃ n : ℕ, 2 * (a + clock (fun k => u k ω) n) * δ <
      |∑ j ∈ Finset.range n, D j ω|}).indicator (fun _ => (1 : ℝ)) | F 0] ≤ᵐ[μ]
      fun _ => (smallConstant p * C * a ^ (1 - p) / (p - 1)) / δ ^ p := by
  let X : Ω → ℝ≥0∞ := fun ω => ⨆ n : ℕ,
    ENNReal.ofReal (|∑ j ∈ Finset.range n, D j ω / (a + clock (fun k => u k ω) (j + 1))| ^ p)
  have hQ (n : ℕ) : Measurable (fun ω => clock (fun k => u k ω) n) :=
    Finset.measurable_sum _ fun j _ => (hu j).mono (F.le j) le_rfl
  have hX : Measurable X := by
    apply Measurable.iSup
    intro n
    exact ((continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ =>
      ((hD j).mono (F.le (j + 1)) le_rfl).div (measurable_const.add (hQ (j + 1))))).pow_const p).ennreal_ofReal
  have hE : MeasurableSet {ω | ∃ n : ℕ, 2 * (a + clock (fun k => u k ω) n) * δ <
      |∑ j ∈ Finset.range n, D j ω|} := by
    simp only [Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt
      ((measurable_const.mul (measurable_const.add (hQ n))).mul_const δ)
      (continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ =>
        (hD j).mono (F.le (j + 1)) le_rfl))
  have hB : 0 ≤ smallConstant p * C * a ^ (1 - p) / (p - 1) := by
    have hsmall := (small_constant_pos hp).le
    have hp0 : 0 < p - 1 := by linarith
    positivity
  apply GramCov.LinearMartingale.conditional_tail_of_subset (F 0) μ (F.le 0) X hX _ hE (δ ^ p)
    (smallConstant p * C * a ^ (1 - p) / (p - 1)) (Real.rpow_pos_of_pos hδ _) hB _
    (normalized_predictable_moment μ F u D hu hu0 hD hI hmean p a C hp hp2 ha hC hmom)
  rintro ω ⟨n, hn⟩
  have hex : ∃ k : ℕ, k ≤ n ∧ δ <
      |∑ j ∈ Finset.range k, D j ω / (a + clock (fun l => u l ω) (j + 1))| := by
    by_contra h
    push_neg at h
    have hb := normalized_clock_prefix_bound (fun k => u k ω) (fun j => D j ω)
      (fun k => hu0 k ω) a δ ha n h
    exact hn.not_ge hb
  obtain ⟨k, _, hk⟩ := hex
  exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hδ.le hk.le (by linarith))).trans
    (le_iSup (fun n => ENNReal.ofReal (|∑ j ∈ Finset.range n,
      D j ω / (a + clock (fun l => u l ω) (j + 1))| ^ p)) k)

theorem uniform_predictable_clock_bad_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p C ε η : ℝ)
    (hp : 1 < p) (hp2 : p ≤ 2) (hC : 0 ≤ C) (hε : 0 < ε) (hη : 0 < η) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (F : Filtration ℕ mΩ) (u D : ℕ → Ω → ℝ),
      (∀ n, Measurable[F n] (u n)) → (∀ n ω, 0 ≤ u n ω) →
      (∀ n, Measurable[F (n + 1)] (D n)) → (∀ n, Integrable (D n) μ) →
      (∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (|D n ω| ^ p))
        ≤ᵐ[μ] fun ω => ENNReal.ofReal (C * u n ω)) →
      μ[({ω | ∃ n : ℕ, ε * clock (fun k => u k ω) n + R <
        |∑ j ∈ Finset.range n, D j ω|}).indicator (fun _ => (1 : ℝ)) | F 0] ≤ᵐ[μ]
        fun _ => η := by
  let K := (smallConstant p * C / (p - 1)) / (ε / 2) ^ p
  obtain ⟨a, ha, hb⟩ := GramCov.BlockLower.exists_power_tail_cutoff p K η hp hη
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  refine ⟨ε * a, mul_nonneg hε.le ha0.le, ?_⟩
  intro F u D hu hu0 hD hI hmean hmom
  have h := predictable_clock_tail μ F u D hu hu0 hD hI hmean p a C (ε / 2)
    hp hp2 ha0 hC (by positivity) hmom
  have he (n : ℕ) (ω : Ω) : 2 * (a + clock (fun k => u k ω) n) * (ε / 2) =
      ε * clock (fun k => u k ω) n + ε * a := by ring
  simp_rw [he] at h
  have hr : (smallConstant p * C * a ^ (1 - p) / (p - 1)) / (ε / 2) ^ p =
      K * a ^ (1 - p) := by dsimp [K]; ring
  exact h.trans (ae_of_all μ fun _ => by rw [hr]; exact hb)

theorem conditional_good_of_bad {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E : Set Ω) (hE : MeasurableSet E) (η : ℝ)
    (hbad : μ[E.indicator (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ] fun _ => η) :
    (fun _ => 1 - η) ≤ᵐ[μ] μ[Eᶜ.indicator (fun _ => (1 : ℝ)) | m] := by
  have he : E.indicator (fun _ => (1 : ℝ)) + Eᶜ.indicator (fun _ => (1 : ℝ)) = fun _ => 1 := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [hω]
  have hsum := condExp_add (μ := μ) ((integrable_const (1 : ℝ)).indicator hE)
    ((integrable_const (1 : ℝ)).indicator hE.compl) m
  rw [he, condExp_const hm] at hsum
  filter_upwards [hsum, hbad] with ω he hb
  simp only [Pi.add_apply] at he
  linarith

theorem uniform_predictable_clock_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p C ε η : ℝ)
    (hp : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε) (hη : 0 < η) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (F : Filtration ℕ mΩ) (u D : ℕ → Ω → ℝ),
      (∀ n, Measurable[F n] (u n)) → (∀ n ω, 0 ≤ u n ω) →
      (∀ n, Measurable[F (n + 1)] (D n)) → (∀ n, Integrable (D n) μ) →
      (∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (|D n ω| ^ p))
        ≤ᵐ[μ] fun ω => ENNReal.ofReal (C * u n ω)) →
      (fun _ => 1 - η) ≤ᵐ[μ]
        μ[({ω | ∀ n : ℕ, |∑ j ∈ Finset.range n, D j ω| ≤
          ε * clock (fun k => u k ω) n + R}).indicator (fun _ => (1 : ℝ)) | F 0] := by
  let C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  obtain ⟨R, hR, htail⟩ := uniform_predictable_clock_bad_probability μ p C' ε η hp hp2 hC' hε hη
  refine ⟨R, hR, ?_⟩
  intro F u D hu hu0 hD hI hmean hmom
  have hmom' (n : ℕ) : positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (|D n ω| ^ p))
      ≤ᵐ[μ] fun ω => ENNReal.ofReal (C' * u n ω) := by
    filter_upwards [hmom n] with ω hω
    exact hω.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (hu0 n ω)))
  have hb := htail F u D hu hu0 hD hI hmean hmom'
  let E : Set Ω := {ω | ∃ n : ℕ, ε * clock (fun k => u k ω) n + R < |∑ j ∈ Finset.range n, D j ω|}
  have hE : MeasurableSet E := by
    simp only [E, Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt
      ((measurable_const.mul (Finset.measurable_sum _ fun j _ => (hu j).mono (F.le j) le_rfl)).add_const R)
      (continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ => (hD j).mono (F.le (j + 1)) le_rfl))
  have he : {ω | ∀ n : ℕ, |∑ j ∈ Finset.range n, D j ω| ≤ ε * clock (fun k => u k ω) n + R} = Eᶜ := by
    ext ω
    simp only [Set.mem_compl_iff, E, Set.mem_setOf_eq, not_exists, not_lt]
  rw [he]
  exact conditional_good_of_bad (F 0) μ (F.le 0) E hE η hb

end GramCov.PredictableClock
