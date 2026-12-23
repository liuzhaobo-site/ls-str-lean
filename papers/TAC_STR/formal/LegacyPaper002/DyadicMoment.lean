import LegacyPaper002.MomentMax

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
namespace Paper002.Moment

theorem weighted_power_sum {ι : Type*} (I : Finset ι) (w x : ι → ℝ) (p : ℝ)
    (hp : 1 ≤ p) (hw : ∀ i ∈ I, 0 < w i) (hx : ∀ i ∈ I, 0 ≤ x i)
    (hbudget : ∑ i ∈ I, w i ≤ 1) :
    (∑ i ∈ I, x i) ^ p ≤ ∑ i ∈ I, (w i) ^ (1 - p) * (x i) ^ p := by
  have hp0 : 0 < p := by linarith
  have h := (convexOn_rpow hp).map_add_sum_le
    (t := I) (w := w) (p := fun i => x i / w i) (v := 1 - ∑ i ∈ I, w i) (q := (0 : ℝ))
    (fun i hi => (hw i hi).le) (by ring)
    (fun i hi => div_nonneg (hx i hi) (hw i hi).le)
    (sub_nonneg.mpr hbudget) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.zero_rpow hp0.ne'] at h
  have he : (∑ i ∈ I, w i * (x i / w i)) = ∑ i ∈ I, x i := by
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [(hw i hi).ne']
  rw [he] at h
  have ht (i : ι) (hi : i ∈ I) : w i * (x i / w i) ^ p = w i ^ (1 - p) * x i ^ p := by
    rw [Real.div_rpow (hx i hi) (hw i hi).le, Real.rpow_sub (hw i hi), Real.rpow_one]
    ring
  simpa only [Finset.sum_congr rfl ht] using h

theorem geometric_weight_budget (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 - r) * r ^ k ≤ 1 := by
  have he : ∑ k ∈ Finset.range N, (1 - r) * r ^ k = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [he]
  linarith [pow_nonneg hr N]

theorem positive_moment_iSup_le {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X : ℕ → Ω → ℝ≥0∞) (hX : ∀ n, Measurable (X n))
    (hmono : Monotone X) (C : Ω → ℝ≥0∞) (hC : Measurable[m] C)
    (hbound : ∀ n, positiveConditionalMoment m μ (X n) ≤ᵐ[μ] C) :
    positiveConditionalMoment m μ (fun ω => ⨆ n : ℕ, X n ω) ≤ᵐ[μ] C := by
  apply positive_moment_le_of_integrals m μ hm _ C (Measurable.iSup hX) hC
  intro S hS
  rw [lintegral_iSup hX hmono]
  apply iSup_le
  intro n
  rw [← positive_moment_set_integral m μ hm (X n) (hX n) S hS]
  exact lintegral_mono_ae (ae_restrict_of_ae (hbound n))

theorem weighted_conditional_series {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hX0 : ∀ n ω, 0 ≤ X n ω)
    (p : ℝ) (hp : 1 ≤ p) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (hwSum : ∀ N, ∑ n ∈ Finset.range N, w n ≤ 1)
    (W : Ω → ℝ≥0∞) (hW : Measurable[m] W) (A : ℕ → ℝ≥0∞) (K : ℝ≥0∞)
    (hMom : ∀ n, positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (X n ω ^ p)) ≤ᵐ[μ]
      fun ω => W ω * A n)
    (hAK : ∀ N, ∑ n ∈ Finset.range N, ENNReal.ofReal (w n ^ (1 - p)) * A n ≤ K) :
    positiveConditionalMoment m μ (fun ω => ⨆ N : ℕ,
      ENNReal.ofReal ((∑ n ∈ Finset.range N, X n ω) ^ p)) ≤ᵐ[μ]
      fun ω => W ω * K := by
  letI : MeasurableSpace Ω := mΩ
  have hP (N : ℕ) : Measurable (fun ω => ENNReal.ofReal ((∑ n ∈ Finset.range N, X n ω) ^ p)) :=
    ((Finset.measurable_sum _ (fun n _ => hX n)).pow_const p).ennreal_ofReal
  have hmono : Monotone (fun N ω => ENNReal.ofReal ((∑ n ∈ Finset.range N, X n ω) ^ p)) := by
    intro N M hNM ω
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow (Finset.sum_nonneg (fun n _ => hX0 n ω))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) (fun n _ _ => hX0 n ω)) (by linarith)
  apply positive_moment_iSup_le m μ hm _ hP hmono _ (hW.mul measurable_const)
  intro N
  let Y : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (w n ^ (1 - p)) * ENNReal.ofReal (X n ω ^ p)
  have hY (n : ℕ) : Measurable (Y n) := measurable_const.mul ((hX n).pow_const p).ennreal_ofReal
  have hpoint : (fun ω => ENNReal.ofReal ((∑ n ∈ Finset.range N, X n ω) ^ p)) ≤ᵐ[μ]
      fun ω => ∑ n ∈ Finset.range N, Y n ω := ae_of_all μ fun ω => by
    have h := ENNReal.ofReal_le_ofReal
      (weighted_power_sum (Finset.range N) w (fun n => X n ω) p hp
        (fun n _ => hw n) (fun n _ => hX0 n ω) (hwSum N))
    rw [ENNReal.ofReal_sum_of_nonneg] at h
    · simpa only [Y, ENNReal.ofReal_mul (Real.rpow_nonneg (hw _).le _)] using h
    · intro n _
      exact mul_nonneg (Real.rpow_nonneg (hw n).le _) (Real.rpow_nonneg (hX0 n ω) p)
  have hmon := positive_moment_mono m μ hm _ _ (hP N)
    (Finset.measurable_sum _ (fun n _ => hY n)) hpoint
  have hsum := positive_moment_finset_sum (Finset.range N) m μ hm Y hY
  have hPull (n : ℕ) : positiveConditionalMoment m μ (Y n) =ᵐ[μ]
      fun ω => ENNReal.ofReal (w n ^ (1 - p)) *
        positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (X n ω ^ p)) ω :=
    positive_moment_pullout m μ hm _ _ ((hX n).pow_const p).ennreal_ofReal measurable_const
  filter_upwards [hmon, hsum, ae_all_iff.mpr hPull, ae_all_iff.mpr hMom] with ω hmon hsum hpull hmom
  rw [hsum] at hmon
  have hle : (∑ n ∈ Finset.range N, positiveConditionalMoment m μ (Y n) ω) ≤
      W ω * ∑ n ∈ Finset.range N, ENNReal.ofReal (w n ^ (1 - p)) * A n := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    rw [hpull n]
    have h := mul_le_mul_left' (hmom n) (ENNReal.ofReal (w n ^ (1 - p)))
    simpa only [mul_left_comm] using h
  exact hmon.trans (hle.trans (mul_le_mul_left' (hAK N) _))

theorem geometric_weight_identity (r p : ℝ) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    ((1 - r) * r ^ n) ^ (1 - p) * (r ^ p) ^ n =
      (1 - r) ^ (-p) * ((1 - r) * r ^ n) := by
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  rw [Real.mul_rpow h1.le (pow_nonneg hr.le n),
    ← Real.rpow_natCast_mul hr.le n (1 - p), ← Real.rpow_mul_natCast hr.le p n,
    mul_assoc, ← Real.rpow_add hr]
  have he : (n : ℝ) * (1 - p) + p * n = n := by ring
  rw [he, Real.rpow_natCast]
  have hc : (1 - r) ^ (1 - p) = (1 - r) ^ (-p) * (1 - r) := by
    rw [← Real.rpow_add_one h1.ne']
    congr 1; ring
  rw [hc]
  ring

theorem geometric_weighted_moment_budget (r p : ℝ) (hr : 0 < r) (hr1 : r < 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, ((1 - r) * r ^ n) ^ (1 - p) * (r ^ p) ^ n) ≤
      (1 - r) ^ (-p) := by
  simp_rw [geometric_weight_identity r p hr hr1]
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (geometric_weight_budget r hr.le hr1 N)
    (Real.rpow_nonneg (sub_pos.mpr hr1).le (-p))
  simpa only [mul_one] using h

theorem geometric_conditional_series {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hX0 : ∀ n ω, 0 ≤ X n ω)
    (p r : ℝ) (hp : 1 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (W : Ω → ℝ≥0∞) (hW : Measurable[m] W)
    (hMom : ∀ n, positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (X n ω ^ p)) ≤ᵐ[μ]
      fun ω => W ω * ENNReal.ofReal ((r ^ p) ^ n)) :
    positiveConditionalMoment m μ (fun ω => ⨆ N : ℕ,
      ENNReal.ofReal ((∑ n ∈ Finset.range N, X n ω) ^ p)) ≤ᵐ[μ]
      fun ω => W ω * ENNReal.ofReal ((1 - r) ^ (-p)) := by
  apply weighted_conditional_series m μ hm X hX hX0 p hp
    (fun n => (1 - r) * r ^ n) (fun n => mul_pos (sub_pos.mpr hr1) (pow_pos hr n))
    (geometric_weight_budget r hr.le hr1) W hW (fun n => ENNReal.ofReal ((r ^ p) ^ n)) _ hMom
  intro N
  have h := ENNReal.ofReal_le_ofReal (geometric_weighted_moment_budget r p hr hr1 N)
  rw [ENNReal.ofReal_sum_of_nonneg] at h
  · simpa only [ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (sub_pos.mpr hr1).le (pow_nonneg hr.le _)) _)] using h
  · intro n _
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (sub_pos.mpr hr1).le (pow_nonneg hr.le _)) _)
      (pow_nonneg (Real.rpow_nonneg hr.le p) n)

theorem finite_candidate_moment {Ω ι : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (I : Finset ι) (hI : I.Nonempty) (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hX0 : ∀ i ω, 0 ≤ X i ω) (p : ℝ) (hp : 0 ≤ p)
    (W : Ω → ℝ≥0∞)
    (hMom : ∀ i, positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (X i ω ^ p)) ≤ᵐ[μ] W) :
    positiveConditionalMoment m μ (fun ω => ENNReal.ofReal ((I.sup' hI (fun i => X i ω)) ^ p)) ≤ᵐ[μ]
      fun ω => (I.card : ℝ≥0∞) * W ω := by
  have hpoint : (fun ω => ENNReal.ofReal ((I.sup' hI (fun i => X i ω)) ^ p)) ≤ᵐ[μ]
      fun ω => ∑ i ∈ I, ENNReal.ofReal (X i ω ^ p) := ae_of_all μ fun ω => by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hI (fun i => X i ω)
    dsimp only
    rw [he]
    exact Finset.single_le_sum (f := fun i => ENNReal.ofReal (X i ω ^ p)) (fun _ _ => bot_le) hi
  have hmax : Measurable (fun ω => I.sup' hI (fun i => X i ω)) := by
    have he : (fun ω => I.sup' hI (fun i => X i ω)) = I.sup' hI X := by
      funext ω
      rw [Finset.sup'_apply]
    rw [he]
    exact Finset.measurable_sup' hI (fun i _ => hX i)
  have hmon := positive_moment_mono m μ hm _ _
    ((hmax.pow_const p).ennreal_ofReal)
    (Finset.measurable_sum I (fun i _ => ((hX i).pow_const p).ennreal_ofReal)) hpoint
  have hsum := positive_moment_finset_sum I m μ hm
    (fun i ω => ENNReal.ofReal (X i ω ^ p)) (fun i => ((hX i).pow_const p).ennreal_ofReal)
  filter_upwards [hmon, hsum, I.eventually_all.mpr (fun i _ => hMom i)] with ω hmon hsum hmom
  rw [hsum] at hmon
  have h := hmon.trans (Finset.sum_le_sum (fun i hi => hmom i hi))
  simpa only [Finset.sum_const, nsmul_eq_mul] using h

theorem dyadic_ratio_properties (p : ℝ) (hp : 2 < p) :
    0 < (2 : ℝ) ^ (1 / p - 1 / 2) ∧ (2 : ℝ) ^ (1 / p - 1 / 2) < 1 := by
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
  have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hp
  linarith

theorem dyadic_count_moment_identity (p : ℝ) (hp : 0 < p) (k : ℕ) :
    (2 : ℝ) ^ k * ((2 : ℝ) ^ (-p / 2)) ^ k =
      (((2 : ℝ) ^ (1 / p - 1 / 2)) ^ p) ^ k := by
  rw [← mul_pow]
  have he : (2 : ℝ) * (2 : ℝ) ^ (-p / 2) = ((2 : ℝ) ^ (1 / p - 1 / 2)) ^ p := by
    calc
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-p / 2) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 + (-p / 2)) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = _ := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        field_simp [hp.ne']
        <;> ring
  rw [he]

theorem dyadic_candidates_nonempty (k : ℕ) : (Finset.univ : Finset (Fin (2 ^ k))).Nonempty :=
  ⟨⟨0, pow_pos (by norm_num : (0 : ℕ) < 2) k⟩, Finset.mem_univ _⟩

noncomputable def dyadicMaximum {Ω : Type*} (X : (k : ℕ) → Fin (2 ^ k) → Ω → ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  Finset.univ.sup' (dyadic_candidates_nonempty k) (fun i => X k i ω)

theorem dyadic_candidate_series {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X : (k : ℕ) → Fin (2 ^ k) → Ω → ℝ)
    (hX : ∀ k i, Measurable (X k i)) (hX0 : ∀ k i ω, 0 ≤ X k i ω)
    (p : ℝ) (hp : 2 < p) (W : Ω → ℝ≥0∞) (hW : Measurable[m] W)
    (hMom : ∀ k i, positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (X k i ω ^ p)) ≤ᵐ[μ]
      fun ω => W ω * ENNReal.ofReal (((2 : ℝ) ^ (-p / 2)) ^ k)) :
    positiveConditionalMoment m μ (fun ω => ⨆ N : ℕ,
      ENNReal.ofReal ((∑ k ∈ Finset.range N, dyadicMaximum X k ω) ^ p)) ≤ᵐ[μ]
      fun ω => W ω * ENNReal.ofReal ((1 - (2 : ℝ) ^ (1 / p - 1 / 2)) ^ (-p)) := by
  have hmax (k : ℕ) : Measurable (dyadicMaximum X k) := by
    have he : dyadicMaximum X k = Finset.univ.sup' (dyadic_candidates_nonempty k) (X k) := by
      funext ω
      rw [Finset.sup'_apply]
      rfl
    rw [he]
    exact Finset.measurable_sup' _ (fun i _ => hX k i)
  have hmax0 (k : ℕ) (ω : Ω) : 0 ≤ dyadicMaximum X k ω := by
    obtain ⟨i, hi⟩ := dyadic_candidates_nonempty k
    exact (hX0 k i ω).trans (Finset.le_sup' (fun i => X k i ω) hi)
  have hlevel (k : ℕ) : positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (dyadicMaximum X k ω ^ p)) ≤ᵐ[μ]
      fun ω => W ω * ENNReal.ofReal ((((2 : ℝ) ^ (1 / p - 1 / 2)) ^ p) ^ k) := by
    have h := finite_candidate_moment m μ hm Finset.univ (dyadic_candidates_nonempty k)
      (X k) (hX k) (hX0 k) p (by linarith) _ (hMom k)
    have he : ((2 ^ k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ (-p / 2)) ^ k) =
        ENNReal.ofReal ((((2 : ℝ) ^ (1 / p - 1 / 2)) ^ p) ^ k) := by
      rw [← ENNReal.ofReal_natCast (2 ^ k), ← ENNReal.ofReal_mul (Nat.cast_nonneg (2 ^ k))]
      congr 1
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using dyadic_count_moment_identity p (by linarith) k
    filter_upwards [h] with ω hω
    simpa only [Finset.card_univ, Fintype.card_fin, mul_left_comm, ← mul_assoc, he, dyadicMaximum] using hω
  have hr := dyadic_ratio_properties p hp
  exact geometric_conditional_series m μ hm (dyadicMaximum X) hmax hmax0 p _ (by linarith) hr.1 hr.2 W hW hlevel

end Paper002.Moment
