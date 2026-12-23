import LegacyPaper002.VectorMoment

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
namespace Paper002.Moment
variable {Ω : Type*}

theorem memLp_of_positive_power_bound (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X : Ω → ℝ) (hX : Measurable X) (p K : ℝ) (hp : 0 < p)
    (hbound : positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|X ω| ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal K) : MemLp X (ENNReal.ofReal p) μ := by
  have hi := positive_moment_integrable_bound m hm _
    ((continuous_abs.measurable.comp hX).pow_const p) (fun ω => Real.rpow_nonneg (abs_nonneg _) _) K hbound
  apply (integrable_norm_rpow_iff hX.aestronglyMeasurable (by simp [hp]) ENNReal.ofReal_ne_top).mp
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using hi

noncomputable def predictableSum {d : ℕ} (v : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Vec d :=
  ∑ j ∈ Finset.range n, w (j + 1) ω • v j ω

theorem predictable_sum_increment {d : ℕ} (v : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    predictableSum v w (n + 1) ω - predictableSum v w n ω = w (n + 1) ω • v n ω := by
  simp only [predictableSum, Finset.sum_range_succ, add_sub_cancel_left]

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

theorem predictable_coordinate_martingale [IsFiniteMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (v : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (hv : ∀ n, Measurable[F n] (v n)) (hw : ∀ n, Measurable[F (n + 1)] (w (n + 1)))
    (hwi : ∀ n, Integrable (w (n + 1)) μ)
    (hmean : ∀ n, μ[w (n + 1) | F n] =ᵐ[μ] fun _ => 0) (i : Fin d)
    (hvb : ∀ n, ∃ K : ℝ, ∀ᵐ ω ∂μ, ‖v n ω i‖ ≤ K) :
    Martingale (fun n ω => predictableSum v w n ω i) F μ := by
  let G : ℕ → Ω → ℝ := fun n ω => ∑ j ∈ Finset.range n, v j ω i * w (j + 1) ω
  have he : (fun n ω => predictableSum v w n ω i) = G := by
    funext n ω
    simp only [predictableSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, G, mul_comm]
  rw [he]
  have hprod (n : ℕ) : Integrable (fun ω => v n ω i * w (n + 1) ω) μ := by
    obtain ⟨K, hk⟩ := hvb n
    exact (hwi n).bdd_mul' (((measurable_pi_apply i).comp (hv n)).mono (F.le n) le_rfl).aestronglyMeasurable hk
  have had : Adapted F G := by
    intro n
    change StronglyMeasurable[F n] (fun ω => ∑ j ∈ Finset.range n, v j ω i * w (j + 1) ω)
    have he : (fun ω => ∑ j ∈ Finset.range n, v j ω i * w (j + 1) ω) =
        ∑ j ∈ Finset.range n, (fun ω => v j ω i * w (j + 1) ω) := by
      funext ω
      simp only [Finset.sum_apply]
    rw [he]
    apply Finset.stronglyMeasurable_sum
    intro j hj
    have hjn := Finset.mem_range.mp hj
    exact (((measurable_pi_apply i).comp (hv j)).mono (F.mono (Nat.le_of_lt hjn)) le_rfl).stronglyMeasurable.mul
      (((hw j).mono (F.mono (Nat.succ_le_of_lt hjn)) le_rfl).stronglyMeasurable)
  have hGI (n : ℕ) : Integrable (G n) μ := integrable_finset_sum _ (fun j _ => hprod j)
  apply martingale_of_condExp_sub_eq_zero_nat had hGI
  intro n
  have hinc : (fun ω => G (n + 1) ω - G n ω) = fun ω => v n ω i * w (n + 1) ω := by
    funext ω
    dsimp [G]
    rw [Finset.sum_range_succ]
    ring
  change μ[(fun ω => G (n + 1) ω - G n ω) | F n] =ᵐ[μ] fun _ => 0
  rw [hinc]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left
    (((measurable_pi_apply i).comp (hv n)).stronglyMeasurable) (hprod n) (hwi n), hmean n]
    with ω he hw
  simpa only [Pi.mul_apply, hw, mul_zero] using he

theorem local_predictable_bound [IsFiniteMeasure μ] {d : ℕ} {F : Filtration ℕ mΩ}
    (a : Ω → ℝ) (ha : Measurable[F 0] a) (v : ℕ → Ω → Vec d)
    (hbudget : ∀ N ω, ∑ j ∈ Finset.range N, ‖WithLp.toLp 2 (v j ω)‖ ^ 2 ≤ a ω)
    (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (i : Fin d) :
    ∀ᵐ ω ∂μ.restrict {ω | a ω ≤ k}, ‖v n ω i‖ ≤ k + 1 := by
  have hs : MeasurableSet {ω | a ω ≤ k} := measurableSet_le (ha.mono (F.le 0) le_rfl) measurable_const
  filter_upwards [ae_restrict_mem hs] with ω hω
  have haω : a ω ≤ k := hω
  have hx : ‖WithLp.toLp 2 (v n ω)‖ ^ 2 ≤ a ω :=
    (Finset.single_le_sum (fun j (_ : j ∈ Finset.range (n + 1)) => sq_nonneg ‖WithLp.toLp 2 (v j ω)‖)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (hbudget (n + 1) ω)
  have hc := euclidean_coordinate_abs_le (v n ω) i
  rw [Real.norm_eq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 (v n ω)), sq_nonneg (‖WithLp.toLp 2 (v n ω)‖ - 1)]

theorem predictable_norm_power_pullout [IsFiniteMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (v : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (hv : ∀ n, Measurable[F n] (v n)) (hw : ∀ n, Measurable[F (n + 1)] (w (n + 1)))
    (p : ℝ) (n : ℕ) :
    positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal
      (‖WithLp.toLp 2 (predictableSum v w (n + 1) ω - predictableSum v w n ω)‖ ^ p)) =ᵐ[μ]
      fun ω => ENNReal.ofReal (‖WithLp.toLp 2 (v n ω)‖ ^ p) *
        positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (|w (n + 1) ω| ^ p)) ω := by
  have he : (fun ω => ENNReal.ofReal
      (‖WithLp.toLp 2 (predictableSum v w (n + 1) ω - predictableSum v w n ω)‖ ^ p)) =
      (fun ω => ENNReal.ofReal (‖WithLp.toLp 2 (v n ω)‖ ^ p) * ENNReal.ofReal (|w (n + 1) ω| ^ p)) := by
    funext ω
    rw [predictable_sum_increment, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg _) (norm_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), mul_comm]
  rw [he]
  exact positive_moment_pullout (F n) μ (F.le n) _ _
    ((continuous_abs.measurable.comp ((hw n).mono (F.le (n + 1)) le_rfl)).pow_const p).ennreal_ofReal
    ((euclidean_norm_measurable (mΩ := F n) (v n) (hv n)).pow_const p).ennreal_ofReal

theorem predictable_increment_moments [IsFiniteMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (v : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (hv : ∀ n, Measurable[F n] (v n)) (hw : ∀ n, Measurable[F (n + 1)] (w (n + 1)))
    (p C₂ Cₛ : ℝ)
    (hsecond : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (w (n + 1) ω ^ 2)) ≤ᵐ[μ] fun _ => ENNReal.ofReal C₂)
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w (n + 1) ω| ^ p)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Cₛ) :
    (∀ n, positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal
      (‖WithLp.toLp 2 (predictableSum v w (n + 1) ω - predictableSum v w n ω)‖ ^ 2)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (C₂ * ‖WithLp.toLp 2 (v n ω)‖ ^ 2)) ∧
    (∀ n, positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal
      (‖WithLp.toLp 2 (predictableSum v w (n + 1) ω - predictableSum v w n ω)‖ ^ p)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (Cₛ * (‖WithLp.toLp 2 (v n ω)‖ ^ 2) ^ (p / 2))) := by
  constructor
  · intro n
    have he := predictable_norm_power_pullout (μ := μ) F v w hv hw 2 n
    simp only [Real.rpow_two, sq_abs] at he
    filter_upwards [he, hsecond n] with ω he hs
    calc
      _ = ENNReal.ofReal (‖WithLp.toLp 2 (v n ω)‖ ^ 2) * positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (w (n + 1) ω ^ 2)) ω := he
      _ ≤ ENNReal.ofReal (‖WithLp.toLp 2 (v n ω)‖ ^ 2) * ENNReal.ofReal C₂ := mul_le_mul_left' hs _
      _ = _ := by rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
  · intro n
    filter_upwards [predictable_norm_power_pullout (μ := μ) F v w hv hw p n, hhigh n] with ω he hs
    calc
      _ = ENNReal.ofReal (‖WithLp.toLp 2 (v n ω)‖ ^ p) * positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|w (n + 1) ω| ^ p)) ω := he
      _ ≤ ENNReal.ofReal (‖WithLp.toLp 2 (v n ω)‖ ^ p) * ENNReal.ofReal Cₛ := mul_le_mul_left' hs _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
        have he := scaled_budget_power ‖WithLp.toLp 2 (v n ω)‖ 1 p (norm_nonneg _) zero_le_one
        simp only [mul_one, Real.one_rpow] at he
        rw [he]
        congr 1; ring

theorem predictable_random_budget_high_moment [IsFiniteMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (v : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (hv : ∀ n, Measurable[F n] (v n)) (hw : ∀ n, Measurable[F (n + 1)] (w (n + 1)))
    (a : Ω → ℝ) (ha : Measurable[F 0] a)
    (hbudget : ∀ N ω, ∑ j ∈ Finset.range N, ‖WithLp.toLp 2 (v j ω)‖ ^ 2 ≤ a ω)
    (p C₂ Cₛ : ℝ) (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hmean : ∀ n, μ[w (n + 1) | F n] =ᵐ[μ] fun _ => 0)
    (hsecond : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (w (n + 1) ω ^ 2)) ≤ᵐ[μ] fun _ => ENNReal.ofReal C₂)
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w (n + 1) ω| ^ p)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Cₛ) :
    positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ,
      ENNReal.ofReal (‖WithLp.toLp 2 (predictableSum v w n ω)‖ ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (vectorConstant d p C₂ Cₛ * a ω ^ (p / 2)) := by
  let M := predictableSum v w
  let b : ℕ → Ω → ℝ := fun j ω => ‖WithLp.toLp 2 (v j ω)‖ ^ 2
  have hb (j : ℕ) : Measurable (b j) := (euclidean_norm_measurable _ ((hv j).mono (F.le j) le_rfl)).pow_const 2
  have hb0 (j : ℕ) (ω : Ω) : 0 ≤ b j ω := sq_nonneg _
  have hwi (n : ℕ) : Integrable (w (n + 1)) μ := by
    have hLp := memLp_of_positive_power_bound (F n) μ (F.le n) (w (n + 1))
      ((hw n).mono (F.le (n + 1)) le_rfl) p Cₛ (by linarith) (hhigh n)
    apply hLp.integrable
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  have hM (n : ℕ) : Measurable (M n) := by
    have h := Finset.measurable_sum (Finset.range n) (fun j _ =>
      ((hw j).mono (F.le (j + 1)) le_rfl).smul ((hv j).mono (F.le j) le_rfl))
    simpa only [M, predictableSum, Finset.sum_apply] using h
  have hX : Measurable (fun ω => ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2 (M n ω)‖ ^ p)) :=
    Measurable.iSup (fun n => ((euclidean_norm_measurable _ (hM n)).pow_const p).ennreal_ofReal)
  have hk (k : ℕ) : ∀ᵐ ω ∂μ, a ω ≤ (k : ℝ) →
      positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2 (M n ω)‖ ^ p)) ω ≤
        ENNReal.ofReal (vectorConstant d p C₂ Cₛ * a ω ^ (p / 2)) := by
    let S := {ω | a ω ≤ (k : ℝ)}
    have hS : MeasurableSet[F 0] S := measurableSet_le ha measurable_const
    have hS0 : MeasurableSet S := F.le 0 _ hS
    have hmS (n : ℕ) : (μ.restrict S)[w (n + 1) | F n] =ᵐ[μ.restrict S] fun _ => 0 :=
      (condExp_restrict_ae_eq_restrict (F.le n) (F.mono (Nat.zero_le n) _ hS) (hwi n)).trans
        (ae_restrict_of_ae (hmean n))
    have hsecondS (n : ℕ) : positiveConditionalMoment (F n) (μ.restrict S)
        (fun ω => ENNReal.ofReal (w (n + 1) ω ^ 2)) ≤ᵐ[μ.restrict S] fun _ => ENNReal.ofReal C₂ := by
      filter_upwards [positive_moment_restrict (F n) μ (F.le n) _
        (((hw n).mono (F.le (n + 1)) le_rfl).pow_const 2).ennreal_ofReal
        S (F.mono (Nat.zero_le n) _ hS), ae_restrict_of_ae (hsecond n)] with ω he hs
      exact he.le.trans hs
    have hhighS (n : ℕ) : positiveConditionalMoment (F n) (μ.restrict S)
        (fun ω => ENNReal.ofReal (|w (n + 1) ω| ^ p)) ≤ᵐ[μ.restrict S] fun _ => ENNReal.ofReal Cₛ := by
      filter_upwards [positive_moment_restrict (F n) μ (F.le n) _
        ((continuous_abs.measurable.comp ((hw n).mono (F.le (n + 1)) le_rfl)).pow_const p).ennreal_ofReal
        S (F.mono (Nat.zero_le n) _ hS), ae_restrict_of_ae (hhigh n)] with ω he hs
      exact he.le.trans hs
    have hMcoord (i : Fin d) : Martingale (fun n ω => M n ω i) F (μ.restrict S) := by
      apply predictable_coordinate_martingale (μ := μ.restrict S) F v w hv hw
        (fun n => (hwi n).integrableOn) hmS i
      intro n
      exact ⟨(k : ℝ) + 1, local_predictable_bound a ha v hbudget (k : ℝ) (Nat.cast_nonneg k) n i⟩
    have hmom := predictable_increment_moments (μ := μ.restrict S) F v w hv hw p C₂ Cₛ hsecondS hhighS
    have hlocal := coordinatewise_random_budget_high_moment hp hMcoord
      (fun ω => by simp [M, predictableSum]) a ha b hb hb0 hbudget C₂ Cₛ hC₂ hCₛ hmom.1 hmom.2
    have hr := positive_moment_restrict (F 0) μ (F.le 0) _ hX S hS
    have hh : ∀ᵐ ω ∂μ.restrict S,
        positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2 (M n ω)‖ ^ p)) ω ≤
          ENNReal.ofReal (vectorConstant d p C₂ Cₛ * a ω ^ (p / 2)) := by
      filter_upwards [hr, hlocal] with ω he hl
      exact he.symm.le.trans hl
    exact (ae_restrict_iff' hS0).mp hh
  have hAll := ae_all_iff.mpr hk
  filter_upwards [hAll] with ω hω
  obtain ⟨k, hk⟩ := exists_nat_gt (a ω)
  exact hω k hk.le

end Paper002.Moment
