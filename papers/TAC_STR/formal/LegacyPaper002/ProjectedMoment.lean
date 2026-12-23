import LegacyPaper002.KnownHorizon
import LegacyPaper002.IntervalMatrix

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
namespace Paper002.Moment
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

theorem martingale_initial_multiplier_ae [IsFiniteMeasure μ] {F : Filtration ℕ mΩ}
    {f : ℕ → Ω → ℝ} (hf : Martingale f F μ) (c : Ω → ℝ) (hc : Measurable[F 0] c)
    (hbound : ∃ K : ℝ, ∀ᵐ ω ∂μ, ‖c ω‖ ≤ K) :
    Martingale (fun n ω => c ω * f n ω) F μ := by
  have hcF (n : ℕ) : Measurable[F n] c := hc.mono (F.mono (Nat.zero_le n)) le_rfl
  have hcM : Measurable c := hc.mono (F.le 0) le_rfl
  obtain ⟨K,hK⟩ := hbound
  have hi (n : ℕ) : Integrable (fun ω => c ω * f n ω) μ :=
    (hf.integrable n).bdd_mul' hcM.aestronglyMeasurable hK
  refine ⟨fun n => (hcF n).stronglyMeasurable.mul (hf.adapted n), ?_⟩
  intro i j hij
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (hcF i).stronglyMeasurable (hi j)
    (hf.integrable j), hf.condExp_ae_eq hij] with ω he hf
  simpa only [Pi.mul_apply, hf] using he

theorem finite_martingale_sum {ι : Type*} [IsFiniteMeasure μ] {F : Filtration ℕ mΩ}
    (I : Finset ι) (G : ι → ℕ → Ω → ℝ) (hG : ∀ i ∈ I, Martingale (G i) F μ) :
    Martingale (fun n ω => ∑ i ∈ I, G i n ω) F μ := by
  classical
  have h : Martingale (∑ i ∈ I, G i) F μ := by
    revert hG
    induction I using Finset.induction_on with
    | empty => intro _; simpa only [Finset.sum_empty] using martingale_zero ℝ F μ
    | @insert i I hi ih =>
      intro hG
      rw [Finset.sum_insert hi]
      exact (hG i (Finset.mem_insert_self i I)).add
        (ih (fun j hj => hG j (Finset.mem_insert_of_mem hj)))
  have he : (∑ i ∈ I, G i) = (fun n ω => ∑ i ∈ I, G i n ω) := by
    funext n ω
    simp only [Finset.sum_apply]
  rw [he] at h
  exact h

theorem initial_projection_martingale [IsFiniteMeasure μ] {d : ℕ} {F : Filtration ℕ mΩ}
    {N : ℕ → Ω → Vec d} (hN : Martingale N F μ) (a : Ω → Vec d)
    (ha : Measurable[F 0] a)
    (hbound : ∀ i : Fin d, ∃ K : ℝ, ∀ᵐ ω ∂μ, ‖a ω i‖ ≤ K) :
    Martingale (fun n ω => a ω ⬝ᵥ N n ω) F μ := by
  apply finite_martingale_sum (Finset.univ : Finset (Fin d)) (fun i n ω => a ω i * N n ω i)
  intro i _
  exact martingale_initial_multiplier_ae (coordinate_martingale hN i) _
    ((measurable_pi_apply i).comp ha) (hbound i)

theorem vector_martingale_restrict_initial [IsFiniteMeasure μ] {d : ℕ} {F : Filtration ℕ mΩ}
    {N : ℕ → Ω → Vec d} (hN : Martingale N F μ) (S : Set Ω) (hS : MeasurableSet[F 0] S) :
    Martingale N F (μ.restrict S) := by
  refine ⟨hN.adapted, ?_⟩
  intro i j hij
  exact (condExp_restrict_ae_eq_restrict (F.le i) (F.mono (Nat.zero_le i) _ hS) (hN.integrable j)).trans
    (ae_restrict_of_ae (hN.condExp_ae_eq hij))

omit mΩ in
theorem initial_projection_increment {d : ℕ} (N : ℕ → Ω → Vec d)
    (a : Ω → Vec d) (j : ℕ) (ω : Ω) :
    increment (fun n ω => a ω ⬝ᵥ N n ω) j ω = a ω ⬝ᵥ (N (j + 1) ω - N j ω) := by
  rw [dotProduct_sub]
  rfl

theorem localized_projection_maximal [IsFiniteMeasure μ] {d : ℕ} {F : Filtration ℕ mΩ}
    {N : ℕ → Ω → Vec d} (hN : Martingale N F μ) (hzero : ∀ ω, N 0 ω = 0)
    (a : Ω → Vec d) (ha : Measurable[F 0] a) (τ : Ω → ℕ) (hτm : Measurable[F 0] τ)
    (D : Ω → ℝ) (hD : Measurable[F 0] D)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Measurable[F n] (b n)) (hb0 : ∀ n ω, 0 ≤ b n ω)
    (hbudget : ∀ ω, ∑ n ∈ Finset.range (τ ω), b n ω ≤ D ω)
    (p C₂ Cₛ : ℝ) (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hsecond : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal ((a ω ⬝ᵥ (N (n + 1) ω - N n ω)) ^ 2)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (C₂ * b n ω))
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|a ω ⬝ᵥ (N (n + 1) ω - N n ω)| ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (Cₛ * b n ω ^ (p / 2))) :
    positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal
      ((Doob.runMax (fun n ω => |a ω ⬝ᵥ N n ω|) (τ ω) ω) ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (maximalConstant p C₂ Cₛ * D ω ^ (p / 2)) := by
  let M : ℕ → Ω → ℝ := fun n ω => a ω ⬝ᵥ N n ω
  have hM (n : ℕ) : Measurable (M n) := measurable_dot_product d a (N n)
    (ha.mono (F.le 0) le_rfl) ((hN.stronglyMeasurable n).measurable.mono (F.le n) le_rfl)
  have hmax (n : ℕ) : Measurable (Doob.runMax (fun n ω => |M n ω|) n) :=
    Finset.measurable_range_sup'' (fun j _ => continuous_abs.measurable.comp (hM j))
  have hZ : Measurable (fun ω => ENNReal.ofReal ((Doob.runMax (fun n ω => |M n ω|) (τ ω) ω) ^ p)) :=
    ((measurable_natural_selection _ hmax τ (hτm.mono (F.le 0) le_rfl)).pow_const p).ennreal_ofReal
  have hτ : IsStoppingTime F τ := fun n =>
    F.mono (Nat.zero_le n) _ (measurableSet_le hτm measurable_const)
  have hnA : Measurable[F 0] (fun ω => ‖WithLp.toLp 2 (a ω)‖) := euclidean_norm_measurable (mΩ := F 0) a ha
  have hd (n : ℕ) : Measurable (fun ω => a ω ⬝ᵥ (N (n + 1) ω - N n ω)) :=
    measurable_dot_product d a _ (ha.mono (F.le 0) le_rfl)
      (((hN.stronglyMeasurable (n + 1)).measurable.mono (F.le (n + 1)) le_rfl).sub
        ((hN.stronglyMeasurable n).measurable.mono (F.le n) le_rfl))
  have hk (k : ℕ) : ∀ᵐ ω ∂μ, ‖WithLp.toLp 2 (a ω)‖ ≤ (k : ℝ) →
      positiveConditionalMoment (F 0) μ
        (fun ω => ENNReal.ofReal ((Doob.runMax (fun n ω => |M n ω|) (τ ω) ω) ^ p)) ω ≤
        ENNReal.ofReal (maximalConstant p C₂ Cₛ * D ω ^ (p / 2)) := by
    let S := {ω | ‖WithLp.toLp 2 (a ω)‖ ≤ (k : ℝ)}
    have hS : MeasurableSet[F 0] S := measurableSet_le hnA measurable_const
    have hS0 : MeasurableSet S := F.le 0 _ hS
    have hMG : Martingale M F (μ.restrict S) := by
      apply initial_projection_martingale (vector_martingale_restrict_initial hN S hS) a ha
      intro i
      refine ⟨(k : ℝ), ?_⟩
      filter_upwards [ae_restrict_mem hS0] with ω hω
      rw [Real.norm_eq_abs]
      exact (euclidean_coordinate_abs_le (a ω) i).trans hω
    have hs2 (n : ℕ) : positiveConditionalMoment (F n) (μ.restrict S)
        (fun ω => ENNReal.ofReal (increment M n ω ^ 2)) ≤ᵐ[μ.restrict S]
        fun ω => ENNReal.ofReal (C₂ * b n ω) := by
      have he := positive_moment_restrict (F n) μ (F.le n) _ ((hd n).pow_const 2).ennreal_ofReal
        S (F.mono (Nat.zero_le n) _ hS)
      filter_upwards [he, ae_restrict_of_ae (hsecond n)] with ω he hs
      simpa only [M, initial_projection_increment] using he.le.trans hs
    have hsp (n : ℕ) : positiveConditionalMoment (F n) (μ.restrict S)
        (fun ω => ENNReal.ofReal (|increment M n ω| ^ p)) ≤ᵐ[μ.restrict S]
        fun ω => ENNReal.ofReal (Cₛ * b n ω ^ (p / 2)) := by
      have he := positive_moment_restrict (F n) μ (F.le n) _
        ((continuous_abs.measurable.comp (hd n)).pow_const p).ennreal_ofReal S (F.mono (Nat.zero_le n) _ hS)
      filter_upwards [he, ae_restrict_of_ae (hhigh n)] with ω he hs
      simpa only [M, initial_projection_increment] using he.le.trans hs
    have hlocal := known_horizon_scalar_maximal hMG (fun ω => by simp [M,hzero ω])
      τ hτ D hD b hb hb0 hbudget p C₂ Cₛ hp hC₂ hCₛ hs2 hsp
    have hr := positive_moment_restrict (F 0) μ (F.le 0) _ hZ S hS
    have hh : ∀ᵐ ω ∂μ.restrict S,
        positiveConditionalMoment (F 0) μ
          (fun ω => ENNReal.ofReal ((Doob.runMax (fun n ω => |M n ω|) (τ ω) ω) ^ p)) ω ≤
          ENNReal.ofReal (maximalConstant p C₂ Cₛ * D ω ^ (p / 2)) := by
      filter_upwards [hr,hlocal] with ω he hl
      exact he.symm.le.trans hl
    exact (ae_restrict_iff' hS0).mp hh
  filter_upwards [ae_all_iff.mpr hk] with ω hω
  obtain ⟨k,hk⟩ := exists_nat_gt ‖WithLp.toLp 2 (a ω)‖
  exact hω k hk.le

theorem initial_matrix_fixed_moment [IsFiniteMeasure μ] {d : ℕ} {F : Filtration ℕ mΩ}
    {N : ℕ → Ω → Vec d} (hN : Martingale N F μ) (hzero : ∀ ω, N 0 ω = 0)
    (C : Ω → Mat d) (hC : Measurable[F 0] C) (τ : Ω → ℕ) (hτ : Measurable[F 0] τ)
    (D : Ω → ℝ) (hD : Measurable[F 0] D)
    (b : Fin d → ℕ → Ω → ℝ) (hb : ∀ i n, Measurable[F n] (b i n))
    (hb0 : ∀ i n ω, 0 ≤ b i n ω)
    (hbudget : ∀ i ω, ∑ n ∈ Finset.range (τ ω), b i n ω ≤ D ω)
    (p C₂ Cₛ : ℝ) (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hsecond : ∀ i n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal ((C ω i ⬝ᵥ (N (n + 1) ω - N n ω)) ^ 2)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (C₂ * b i n ω))
    (hhigh : ∀ i n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|C ω i ⬝ᵥ (N (n + 1) ω - N n ω)| ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (Cₛ * b i n ω ^ (p / 2))) :
    positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal
      (‖WithLp.toLp 2 (C ω *ᵥ N (τ ω) ω)‖ ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (vectorConstant d p C₂ Cₛ * D ω ^ (p / 2)) := by
  have hrow (i : Fin d) : Measurable[F 0] (fun ω => C ω i) := (measurable_pi_apply i).comp hC
  let Y : Fin d → Ω → ℝ≥0∞ := fun i ω => ENNReal.ofReal
    ((Doob.runMax (fun n ω => |C ω i ⬝ᵥ N n ω|) (τ ω) ω) ^ p)
  have hY (i : Fin d) : Measurable (Y i) := by
    have hM (n : ℕ) : Measurable (fun ω => C ω i ⬝ᵥ N n ω) :=
      measurable_dot_product d _ _ ((hrow i).mono (F.le 0) le_rfl)
        ((hN.stronglyMeasurable n).measurable.mono (F.le n) le_rfl)
    have hMax (n : ℕ) : Measurable (Doob.runMax (fun n ω => |C ω i ⬝ᵥ N n ω|) n) :=
      Finset.measurable_range_sup'' (fun j _ => continuous_abs.measurable.comp (hM j))
    exact ((measurable_natural_selection _ hMax τ (hτ.mono (F.le 0) le_rfl)).pow_const p).ennreal_ofReal
  have hc (i : Fin d) := localized_projection_maximal hN hzero _ (hrow i) τ hτ D hD
    (b i) (hb i) (hb0 i) (hbudget i) p C₂ Cₛ hp hC₂ hCₛ (hsecond i) (hhigh i)
  have hNt : Measurable (fun ω => N (τ ω) ω) := measurable_natural_selection N
    (fun n => (hN.stronglyMeasurable n).measurable.mono (F.le n) le_rfl) τ (hτ.mono (F.le 0) le_rfl)
  have hV := measurable_matrix_mulVec d C _ (hC.mono (F.le 0) le_rfl) hNt
  have hZ : Measurable (fun ω => ENNReal.ofReal (‖WithLp.toLp 2 (C ω *ᵥ N (τ ω) ω)‖ ^ p)) :=
    ((euclidean_norm_measurable _ hV).pow_const p).ennreal_ofReal
  let L := ENNReal.ofReal ((d : ℝ) ^ (p / 2 - 1))
  have hpoint : (fun ω => ENNReal.ofReal (‖WithLp.toLp 2 (C ω *ᵥ N (τ ω) ω)‖ ^ p)) ≤ᵐ[μ]
      fun ω => L * ∑ i : Fin d, Y i ω := ae_of_all μ fun ω => by
    have h := ENNReal.ofReal_le_ofReal (euclidean_power_coordinate_bound (C ω *ᵥ N (τ ω) ω) p hp)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg d) _), ENNReal.ofReal_sum_of_nonneg] at h
    · apply h.trans
      apply mul_le_mul_left'
      apply Finset.sum_le_sum
      intro i _
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow (abs_nonneg _) _ (by linarith)
      exact Finset.le_sup' (fun n => |C ω i ⬝ᵥ N n ω|)
        (Finset.mem_range.mpr (Nat.lt_succ_self (τ ω)))
    · intro i _
      exact Real.rpow_nonneg (abs_nonneg _) _
  have hmon := positive_moment_mono (F 0) μ (F.le 0) _ _ hZ
    (measurable_const.mul (Finset.measurable_sum _ (fun i _ => hY i))) hpoint
  have hsum := positive_moment_finset_sum Finset.univ (F 0) μ (F.le 0) Y hY
  have hmul := positive_moment_pullout (F 0) μ (F.le 0) (fun ω => ∑ i : Fin d, Y i ω)
    (fun _ => L) (Finset.measurable_sum _ (fun i _ => hY i)) measurable_const
  filter_upwards [hmon,hsum,hmul,ae_all_iff.mpr hc] with ω hmon hsum hmul hc
  rw [hmul,hsum] at hmon
  have h := hmon.trans (mul_le_mul_left' (Finset.sum_le_sum (fun i _ => hc i)) L)
  have he : L * (∑ _i : Fin d, ENNReal.ofReal (maximalConstant p C₂ Cₛ * D ω ^ (p / 2))) =
      ENNReal.ofReal (vectorConstant d p C₂ Cₛ * D ω ^ (p / 2)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, L]
    rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg d) _)]
    congr 1; dsimp [vectorConstant]; ring
  exact h.trans_eq he

end Paper002.Moment
