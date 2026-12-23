import Paper.ClockLocal
import Paper.NoiseSquareLaw
import Paper.RLS

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.PredictableClock

theorem ls_cross_coefficient_bound (a h e Q : ℝ) (ha : 0 < a) (hh : 0 ≤ h)
    (hQ : e ^ 2 / (1 + h) ≤ Q) :
    |2 * e / ((1 + h) * (a + Q))| ≤ 1 + a⁻¹ := by
  have hden : 0 < 1 + h := by linarith
  have hQ0 : 0 ≤ Q := (div_nonneg (sq_nonneg _) hden.le).trans hQ
  have hAQ : 0 < a + Q := by positivity
  have hE : |2 * e| ≤ e ^ 2 + 1 := by
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    nlinarith [sq_nonneg (|e| - 1), sq_abs e]
  rw [abs_div, abs_of_pos (mul_pos hden hAQ), div_le_iff₀ (mul_pos hden hAQ)]
  have hQ' : e ^ 2 ≤ Q * (1 + h) := (div_le_iff₀ hden).mp hQ
  have hai : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  have hprod : 0 ≤ a⁻¹ * Q := mul_nonneg hai hQ0
  have heq : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
  nlinarith [mul_nonneg (by linarith : 0 ≤ a + a⁻¹ * Q) hden.le]

theorem bounded_predictable_noise_mean {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (c w : Ω → ℝ) (hc : Measurable[m] c) (hw : Integrable w μ)
    (hmean : μ[w | m] =ᵐ[μ] fun _ => 0) (B : ℝ) (hB : ∀ ω, ‖c ω‖ ≤ B) :
    Integrable (fun ω => c ω * w ω) μ ∧
      μ[(fun ω => c ω * w ω) | m] =ᵐ[μ] fun _ => 0 := by
  have hI := hw.bdd_mul ((hc.mono hm le_rfl).aestronglyMeasurable) ⟨B, hB⟩
  refine ⟨hI, ?_⟩
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hc.stronglyMeasurable hI hw, hmean]
    with ω he hz
  simpa only [Pi.mul_apply, hz, mul_zero] using he

theorem ls_normalized_cross_mean {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (e h w : ℕ → Ω → ℝ)
    (he : ∀ n, Measurable[F n] (e n)) (hh : ∀ n, Measurable[F n] (h n))
    (hh0 : ∀ n ω, 0 ≤ h n ω) (hw : ∀ n, Integrable (w n) μ)
    (hmean : ∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) (a : ℝ) (ha : 0 < a) (n : ℕ) :
    let u := fun n ω => e n ω ^ 2 / (1 + h n ω)
    let D := fun n ω => 2 * e n ω * w n ω / (1 + h n ω)
    Integrable (fun ω => D n ω / (a + clock (fun k => u k ω) (n + 1))) μ ∧
      μ[(fun ω => D n ω / (a + clock (fun k => u k ω) (n + 1))) | F n] =ᵐ[μ] fun _ => 0 := by
  dsimp only
  let u : ℕ → Ω → ℝ := fun j ω => e j ω ^ 2 / (1 + h j ω)
  have hu (j : ℕ) : Measurable[F j] (u j) := (he j).pow_const 2 |>.div (measurable_const.add (hh j))
  have hu0 (j : ℕ) (ω : Ω) : 0 ≤ u j ω := div_nonneg (sq_nonneg _) (by linarith [hh0 j ω])
  let c : Ω → ℝ := fun ω => 2 * e n ω / ((1 + h n ω) * (a + clock (fun k => u k ω) (n + 1)))
  have hc : Measurable[F n] c := (measurable_const.mul (he n)).div
    ((measurable_const.add (hh n)).mul (measurable_const.add (clock_predictable F u hu n)))
  have hb (ω : Ω) : ‖c ω‖ ≤ 1 + a⁻¹ := by
    rw [Real.norm_eq_abs]
    apply ls_cross_coefficient_bound a (h n ω) (e n ω) _ ha (hh0 n ω)
    change u n ω ≤ clock (fun k => u k ω) (n + 1)
    rw [clock_succ]
    exact le_add_of_nonneg_left (clock_nonnegative _ (fun k => hu0 k ω) n)
  have hs := bounded_predictable_noise_mean (F n) μ (F.le n) c (w n) hc (hw n) (hmean n) _ hb
  have hid : (fun ω => 2 * e n ω * w n ω / (1 + h n ω) /
      (a + clock (fun k => e k ω ^ 2 / (1 + h k ω)) (n + 1))) = fun ω => c ω * w n ω := by
    funext ω
    dsimp [c, u]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hid]
  exact hs

theorem predictable_product_power_bound {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (c w : Ω → ℝ) (hc : Measurable[m] c) (hw : Measurable w) (p C : ℝ)
    (hmom : positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|w ω| ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal C) :
    positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|c ω * w ω| ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (C * |c ω| ^ p) := by
  have hid : (fun ω => ENNReal.ofReal (|c ω * w ω| ^ p)) = fun ω =>
      ENNReal.ofReal (|c ω| ^ p) * ENNReal.ofReal (|w ω| ^ p) := by
    funext ω
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [hid]
  have hpull := positive_moment_pullout m μ hm _ _
    ((continuous_abs.measurable.comp hw).pow_const p).ennreal_ofReal
    ((continuous_abs.measurable.comp hc).pow_const p).ennreal_ofReal
  filter_upwards [hpull, hmom] with ω he hb
  simp only [Function.comp_apply] at he
  rw [he]
  apply (mul_le_mul_left' hb _).trans_eq
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), mul_comm]

theorem ls_cross_coefficient_square (h e : ℝ) (hh : 0 ≤ h) :
    |2 * e / (1 + h)| ^ (2 : ℝ) ≤ 4 * (e ^ 2 / (1 + h)) := by
  rw [Real.rpow_two, sq_abs, div_pow]
  have hd : 0 < 1 + h := by linarith
  apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
  have he : (e ^ 2 / (1 + h)) * (1 + h) = e ^ 2 := div_mul_cancel₀ _ hd.ne'
  have hz : 0 ≤ e ^ 2 * h := mul_nonneg (sq_nonneg _) hh
  nlinarith

theorem ls_cross_conditional_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (e h w : ℕ → Ω → ℝ) (v : ℝ) (hv : 0 < v)
    (he : ∀ n, Measurable[F n] (e n)) (hh : ∀ n, Measurable[F n] (h n))
    (hh0 : ∀ n ω, 0 ≤ h n ω) (hw : ∀ n, Measurable[F (n + 1)] (w n))
    (hvariance : ∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => v) (n : ℕ) :
    positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|2 * e n ω * w n ω / (1 + h n ω)| ^ (2 : ℝ))) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (4 * v * (e n ω ^ 2 / (1 + h n ω))) := by
  have hi := GramCov.NoiseSquare.square_integrable_of_positive_conditional_variance F w v hv hvariance
  have h2 := positive_moment_ofReal (F n) μ (F.le n) (fun ω => w n ω ^ 2)
    (((hw n).mono (F.le (n+1)) le_rfl).pow_const 2) (hi n) (ae_of_all μ fun ω => sq_nonneg _)
  have hb : positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (|w n ω| ^ (2 : ℝ))) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal v := by
    simp only [Real.rpow_two, sq_abs]
    filter_upwards [h2, hvariance n] with ω he hv
    exact le_of_eq (he.trans (congrArg ENNReal.ofReal hv))
  have hprod := predictable_product_power_bound (F n) μ (F.le n)
    (fun ω => 2 * e n ω / (1 + h n ω)) (w n)
    ((measurable_const.mul (he n)).div (measurable_const.add (hh n)))
    ((hw n).mono (F.le (n+1)) le_rfl) 2 v hb
  have hid : (fun ω => ENNReal.ofReal (|2 * e n ω / (1 + h n ω) * w n ω| ^ (2 : ℝ))) =
      fun ω => ENNReal.ofReal (|2 * e n ω * w n ω / (1 + h n ω)| ^ (2 : ℝ)) := by
    funext ω
    congr 3
    ring
  rw [hid] at hprod
  filter_upwards [hprod] with ω hb
  exact hb.trans (ENNReal.ofReal_le_ofReal (by
    have hc := mul_le_mul_of_nonneg_left (ls_cross_coefficient_square (h n ω) (e n ω) (hh0 n ω)) hv.le
    nlinarith))

theorem noise_integrable_of_positive_variance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (v : ℝ) (hv : 0 < v)
    (hw : ∀ n, Measurable[F (n + 1)] (w n))
    (hvariance : ∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => v) (n : ℕ) :
    Integrable (w n) μ := by
  have hi := GramCov.NoiseSquare.square_integrable_of_positive_conditional_variance F w v hv hvariance
  apply ((integrable_const (1 : ℝ)).add (hi n)).mono'
    ((hw n).mono (F.le (n+1)) le_rfl).aestronglyMeasurable
  exact ae_of_all μ fun ω => by
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|w n ω| - 1), sq_abs (w n ω)]

theorem ls_cross_high_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v ε η : ℝ) (hv : 0 < v)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (F : Filtration ℕ mΩ) (e h w : ℕ → Ω → ℝ),
      (∀ n, Measurable[F n] (e n)) → (∀ n, Measurable[F n] (h n)) →
      (∀ n ω, 0 ≤ h n ω) → (∀ n, Measurable[F (n + 1)] (w n)) →
      (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => v) →
      (fun _ => 1 - η) ≤ᵐ[μ]
        μ[({ω | ∀ n : ℕ, |∑ j ∈ Finset.range n,
          2 * e j ω * w j ω / (1 + h j ω)| ≤
          ε * (∑ j ∈ Finset.range n, e j ω ^ 2 / (1 + h j ω)) + R}).indicator
          (fun _ => (1 : ℝ)) | F 0] := by
  obtain ⟨R, hR, htail⟩ := uniform_local_clock_probability μ 2 (4*v) ε η
    (by norm_num) (by norm_num) hε hη
  refine ⟨R, hR, ?_⟩
  intro F e h w he hh hh0 hw hmean hvariance
  let u : ℕ → Ω → ℝ := fun n ω => e n ω ^ 2 / (1 + h n ω)
  let D : ℕ → Ω → ℝ := fun n ω => 2 * e n ω * w n ω / (1 + h n ω)
  have hu (n : ℕ) : Measurable[F n] (u n) := (he n).pow_const 2 |>.div (measurable_const.add (hh n))
  have hu0 (n : ℕ) (ω : Ω) : 0 ≤ u n ω := div_nonneg (sq_nonneg _) (by linarith [hh0 n ω])
  have hD (n : ℕ) : Measurable[F (n + 1)] (D n) :=
    (((measurable_const.mul (he n)).mono (F.mono (Nat.le_succ n)) le_rfl).mul (hw n)).div
      ((measurable_const.add (hh n)).mono (F.mono (Nat.le_succ n)) le_rfl)
  have hwi (n : ℕ) := noise_integrable_of_positive_variance μ F w v hv hw hvariance n
  have hnorm (a : ℝ) (ha : 0 < a) (n : ℕ) :=
    ls_normalized_cross_mean μ F e h w he hh hh0 hwi hmean a ha n
  have hI (a : ℝ) (ha : 0 < a) (n : ℕ) : Integrable
      (fun ω => D n ω / (a + clock (fun k => u k ω) (n+1))) μ := (hnorm a ha n).1
  have hm (a : ℝ) (ha : 0 < a) (n : ℕ) :
      μ[(fun ω => D n ω / (a + clock (fun k => u k ω) (n+1))) | F n] =ᵐ[μ] fun _ => 0 :=
    (hnorm a ha n).2
  exact htail F u D hu hu0 hD hI hm
    (fun n => ls_cross_conditional_moment μ F e h w v hv he hh hh0 hw hvariance n)

theorem centered_noise_power_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (v s r K : ℝ) (hr : 0 ≤ r) (hs : 2 * r ≤ s) (hK : 0 ≤ K)
    (hw : ∀ n, Measurable[F (n+1)] (w n))
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w n ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K) (n : ℕ) :
    positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (|w n ω ^ 2 - v| ^ r)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal (GramCov.NoiseSquare.centeredMomentConstant v r * (1 + K)) := by
  let c : ℕ → Ω → ℝ≥0∞ := fun _ _ => ENNReal.ofReal K
  have hcond (j : ℕ) (S : Set Ω) (hS : MeasurableSet[F j] S) :
      (∫⁻ ω in S, ENNReal.ofReal (|w j ω| ^ s) ∂μ) ≤ ∫⁻ ω in S, c j ω ∂μ := by
    rw [← positive_moment_set_integral (F j) μ (F.le j)
      (fun ω => ENNReal.ofReal (|w j ω| ^ s))
      (((continuous_abs.measurable.comp ((hw j).mono (F.le (j+1)) le_rfl)).pow_const s).ennreal_ofReal)
      S hS]
    exact lintegral_mono_ae (ae_restrict_of_ae (hhigh j))
  have hset := GramCov.NoiseSquare.centered_square_nonnegative_conditional_moment F w v s r hw hr hs c
    (fun _ => measurable_const) hcond n
  apply positive_moment_le_of_integrals (F n) μ (F.le n) _ _
    (((((hw n).mono (F.le (n+1)) le_rfl).pow_const 2).sub_const v).norm.pow_const r).ennreal_ofReal
    measurable_const
  intro S hS
  have h := hset S hS
  have hC : 0 ≤ GramCov.NoiseSquare.centeredMomentConstant v r := by
    dsimp [GramCov.NoiseSquare.centeredMomentConstant]
    positivity
  simpa only [GramCov.NoiseSquare.centeredConditionalMoment, c, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one hK, ← ENNReal.ofReal_mul hC, Real.norm_eq_abs] using h

theorem ls_fraction_bounds (h : ℝ) (hh : 0 ≤ h) : 0 ≤ h / (1 + h) ∧ h / (1 + h) ≤ 1 := by
  have hd : 0 < 1 + h := by linarith
  exact ⟨div_nonneg hh hd.le, (div_le_one hd).mpr (by linarith)⟩

theorem ls_fraction_power_bound (h r : ℝ) (hh : 0 ≤ h) (hr : 1 ≤ r) :
    |h / (1 + h)| ^ r ≤ h / (1 + h) := by
  have hb := ls_fraction_bounds h hh
  rw [abs_of_nonneg hb.1]
  rcases eq_or_lt_of_le hb.1 with hz | hp
  · rw [← hz, Real.zero_rpow (by linarith : r ≠ 0)]
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hb.2 hr

theorem ls_centered_noise_high_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v s K ε η : ℝ) (hv : 0 < v)
    (hs : 2 < s) (hs4 : s ≤ 4) (hK : 0 ≤ K) (hε : 0 < ε) (hη : 0 < η) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (F : Filtration ℕ mΩ) (h w : ℕ → Ω → ℝ),
      (∀ n, Measurable[F n] (h n)) → (∀ n ω, 0 ≤ h n ω) →
      (∀ n, Measurable[F (n+1)] (w n)) →
      (∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => v) →
      (∀ n, positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|w n ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K) →
      (fun _ => 1 - η) ≤ᵐ[μ]
        μ[({ω | ∀ n : ℕ, |∑ j ∈ Finset.range n,
          h j ω / (1 + h j ω) * (w j ω ^ 2 - v)| ≤
          ε * (∑ j ∈ Finset.range n, h j ω / (1 + h j ω)) + R}).indicator
          (fun _ => (1 : ℝ)) | F 0] := by
  let r := s / 2
  let C := GramCov.NoiseSquare.centeredMomentConstant v r * (1 + K)
  have hr : 1 < r := by dsimp [r]; linarith
  have hr2 : r ≤ 2 := by dsimp [r]; linarith
  have hC : 0 ≤ C := by dsimp [C, GramCov.NoiseSquare.centeredMomentConstant]; positivity
  obtain ⟨R, hR, htail⟩ := uniform_predictable_clock_probability μ r C ε η hr hr2 hε hη
  refine ⟨R, hR, ?_⟩
  intro F h w hh hh0 hw hvariance hhigh
  let g : ℕ → Ω → ℝ := fun n ω => h n ω / (1 + h n ω)
  let D : ℕ → Ω → ℝ := fun n ω => g n ω * (w n ω ^ 2 - v)
  have hg (n : ℕ) : Measurable[F n] (g n) := (hh n).div (measurable_const.add (hh n))
  have hg0 (n : ℕ) (ω : Ω) : 0 ≤ g n ω := (ls_fraction_bounds _ (hh0 n ω)).1
  have hgb (n : ℕ) (ω : Ω) : ‖g n ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 n ω)]
    exact (ls_fraction_bounds _ (hh0 n ω)).2
  have hw2I := GramCov.NoiseSquare.square_integrable_of_positive_conditional_variance F w v hv hvariance
  have hcenter := GramCov.NoiseSquare.centered_square_conditional_mean F w v hw2I hvariance
  have hmeanI (n : ℕ) := bounded_predictable_noise_mean (F n) μ (F.le n) (g n)
    (fun ω => w n ω ^ 2 - v) (hg n) ((hw2I n).sub (integrable_const v)) (hcenter n) 1 (hgb n)
  have hD (n : ℕ) : Measurable[F (n+1)] (D n) :=
    ((hg n).mono (F.mono (Nat.le_succ n)) le_rfl).mul ((hw n).pow_const 2 |>.sub_const v)
  have hmom (n : ℕ) : positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|D n ω| ^ r)) ≤ᵐ[μ] fun ω => ENNReal.ofReal (C * g n ω) := by
    have hb := predictable_product_power_bound (F n) μ (F.le n) (g n)
      (fun ω => w n ω ^ 2 - v) (hg n) (((hw n).mono (F.le (n+1)) le_rfl).pow_const 2 |>.sub_const v)
      r C (centered_noise_power_bound μ F w v s r K (by linarith) (by dsimp [r]; linarith) hK hw hhigh n)
    filter_upwards [hb] with ω hb
    exact hb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (ls_fraction_power_bound (h n ω) r (hh0 n ω) hr.le) hC))
  exact htail F g D hg hg0 hD (fun n => (hmeanI n).1) (fun n => (hmeanI n).2) hmom

theorem ls_energy_sum_identity (V e h w : ℕ → ℝ) (v : ℝ)
    (hh : ∀ n, 0 ≤ h n)
    (hid : ∀ n, V (n+1) = V n + w n ^ 2 - (e n + w n) ^ 2 / (1 + h n)) (n : ℕ) :
    V n + (∑ j ∈ Finset.range n, e j ^ 2 / (1 + h j)) =
      V 0 - (∑ j ∈ Finset.range n, 2 * e j * w j / (1 + h j)) +
        (∑ j ∈ Finset.range n, h j / (1 + h j) * (w j ^ 2 - v)) +
        v * (∑ j ∈ Finset.range n, h j / (1 + h j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    rw [hid n]
    have hd : 1 + h n ≠ 0 := by linarith [hh n]
    have hs : w n ^ 2 - (e n + w n) ^ 2 / (1 + h n) + e n ^ 2 / (1 + h n) =
        -(2 * e n * w n / (1 + h n)) +
          h n / (1 + h n) * (w n ^ 2 - v) + v * (h n / (1 + h n)) := by
      field_simp
      ring
    linarith

theorem ls_energy_on_good_events (V e h w : ℕ → ℝ) (v R₁ R₂ : ℝ)
    (hh : ∀ n, 0 ≤ h n) (hV : ∀ n, 0 ≤ V n)
    (hid : ∀ n, V (n+1) = V n + w n ^ 2 - (e n + w n) ^ 2 / (1 + h n))
    (hcross : ∀ n, |∑ j ∈ Finset.range n, 2 * e j * w j / (1 + h j)| ≤
      (1/2 : ℝ) * (∑ j ∈ Finset.range n, e j ^ 2 / (1 + h j)) + R₁)
    (hnoise : ∀ n, |∑ j ∈ Finset.range n, h j / (1 + h j) * (w j ^ 2 - v)| ≤
      (∑ j ∈ Finset.range n, h j / (1 + h j)) + R₂) (n : ℕ) :
    V n + (∑ j ∈ Finset.range n, e j ^ 2 / (1 + h j)) ≤
      2 * (V 0 + (R₁ + R₂) + (v + 1) * (∑ j ∈ Finset.range n, h j / (1 + h j))) := by
  have hs := ls_energy_sum_identity V e h w v hh hid n
  have hc := (neg_le_abs (∑ j ∈ Finset.range n, 2 * e j * w j / (1 + h j))).trans (hcross n)
  have hn := (le_abs_self (∑ j ∈ Finset.range n, h j / (1 + h j) * (w j ^ 2 - v))).trans (hnoise n)
  nlinarith [hV n]

theorem conditional_intersection_lower {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E G : Set Ω) (hE : MeasurableSet E) (hG : MeasurableSet G) (a b : ℝ)
    (h1 : (fun _ => 1 - a) ≤ᵐ[μ] μ[E.indicator (fun _ => (1 : ℝ)) | m])
    (h2 : (fun _ => 1 - b) ≤ᵐ[μ] μ[G.indicator (fun _ => (1 : ℝ)) | m]) :
    (fun _ => 1 - (a + b)) ≤ᵐ[μ] μ[(E ∩ G).indicator (fun _ => (1 : ℝ)) | m] := by
  have iE : Integrable (E.indicator (fun _ => (1 : ℝ))) μ := (integrable_const _).indicator hE
  have iG : Integrable (G.indicator (fun _ => (1 : ℝ))) μ := (integrable_const _).indicator hG
  have iEG : Integrable ((E ∩ G).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator (hE.inter hG)
  have hp : (E.indicator (fun _ => (1 : ℝ)) + G.indicator (fun _ => (1 : ℝ))) ≤ᵐ[μ]
      ((E ∩ G).indicator (fun _ => (1 : ℝ)) + fun _ => 1) := by
    exact ae_of_all μ fun ω => by
      by_cases he : ω ∈ E <;> by_cases hg : ω ∈ G <;> simp [he, hg]
  have hc := condExp_mono (m := m) (iE.add iG) (iEG.add (integrable_const (1 : ℝ))) hp
  filter_upwards [hc, condExp_add iE iG m, condExp_add iEG (integrable_const (1 : ℝ)) m, h1, h2]
    with ω hc he hg h1 h2
  rw [he, hg, condExp_const hm] at hc
  simp only [Pi.add_apply] at hc
  linarith

theorem ls_energy_high_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v s K η : ℝ) (hv : 0 < v)
    (hs : 2 < s) (hs4 : s ≤ 4) (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (F : Filtration ℕ mΩ) (V e h w : ℕ → Ω → ℝ),
      (∀ n, Measurable (V n)) → (∀ n ω, 0 ≤ V n ω) →
      (∀ n, Measurable[F n] (e n)) → (∀ n, Measurable[F n] (h n)) →
      (∀ n ω, 0 ≤ h n ω) → (∀ n, Measurable[F (n+1)] (w n)) →
      (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => v) →
      (∀ n, positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|w n ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K) →
      (∀ n ω, V (n+1) ω = V n ω + w n ω ^ 2 - (e n ω + w n ω) ^ 2 / (1 + h n ω)) →
      (fun _ => 1 - η) ≤ᵐ[μ]
        μ[({ω | ∀ n : ℕ, V n ω + (∑ j ∈ Finset.range n, e j ω ^ 2 / (1 + h j ω)) ≤
          2 * (V 0 ω + R + (v + 1) * (∑ j ∈ Finset.range n, h j ω / (1 + h j ω)))}).indicator
          (fun _ => (1 : ℝ)) | F 0] := by
  obtain ⟨R₁, hR₁, hx⟩ := ls_cross_high_probability μ v (1/2) (η/2) hv (by norm_num) (by positivity)
  obtain ⟨R₂, hR₂, hy⟩ := ls_centered_noise_high_probability μ v s K 1 (η/2) hv hs hs4 hK
    zero_lt_one (by positivity)
  refine ⟨R₁+R₂, add_nonneg hR₁ hR₂, ?_⟩
  intro F V e h w hVm hV he hh hh0 hw hmean hvariance hhigh hid
  let u : ℕ → Ω → ℝ := fun n ω => e n ω ^ 2 / (1 + h n ω)
  let g : ℕ → Ω → ℝ := fun n ω => h n ω / (1 + h n ω)
  let X : ℕ → Ω → ℝ := fun n ω => 2 * e n ω * w n ω / (1 + h n ω)
  let Y : ℕ → Ω → ℝ := fun n ω => g n ω * (w n ω ^ 2 - v)
  let E : Set Ω := {ω | ∀ n : ℕ, |∑ j ∈ Finset.range n, X j ω| ≤
    (1/2 : ℝ) * (∑ j ∈ Finset.range n, u j ω) + R₁}
  let G : Set Ω := {ω | ∀ n : ℕ, |∑ j ∈ Finset.range n, Y j ω| ≤
    (∑ j ∈ Finset.range n, g j ω) + R₂}
  let A : Set Ω := {ω | ∀ n : ℕ, V n ω + (∑ j ∈ Finset.range n, u j ω) ≤
    2 * (V 0 ω + (R₁+R₂) + (v+1) * (∑ j ∈ Finset.range n, g j ω))}
  have hem (j : ℕ) : Measurable (e j) := (he j).mono (F.le j) le_rfl
  have hhm (j : ℕ) : Measurable (h j) := (hh j).mono (F.le j) le_rfl
  have hwm (j : ℕ) : Measurable (w j) := (hw j).mono (F.le (j+1)) le_rfl
  have hum (j : ℕ) : Measurable (u j) := (hem j).pow_const 2 |>.div (measurable_const.add (hhm j))
  have hgm (j : ℕ) : Measurable (g j) := (hhm j).div (measurable_const.add (hhm j))
  have hXm (j : ℕ) : Measurable (X j) :=
    ((measurable_const.mul (hem j)).mul (hwm j)).div (measurable_const.add (hhm j))
  have hYm (j : ℕ) : Measurable (Y j) := (hgm j).mul ((hwm j).pow_const 2 |>.sub_const v)
  have hE : MeasurableSet E := by
    simp only [E, Set.setOf_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le
      (continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ => hXm j))
      ((measurable_const.mul (Finset.measurable_sum _ fun j _ => hum j)).add_const R₁)
  have hG : MeasurableSet G := by
    simp only [G, Set.setOf_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le
      (continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ => hYm j))
      ((Finset.measurable_sum _ fun j _ => hgm j).add_const R₂)
  have hA : MeasurableSet A := by
    simp only [A, Set.setOf_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le
      ((hVm n).add (Finset.measurable_sum _ fun j _ => hum j))
      (measurable_const.mul (((hVm 0).add_const (R₁+R₂)).add
        (measurable_const.mul (Finset.measurable_sum _ fun j _ => hgm j))))
  have hEprob := hx F e h w he hh hh0 hw hmean hvariance
  have hGprob := hy F h w hh hh0 hw hvariance hhigh
  simp only [one_mul] at hGprob
  have hboth := conditional_intersection_lower (F 0) μ (F.le 0) E G hE hG (η/2) (η/2) hEprob hGprob
  have hsub : E ∩ G ⊆ A := by
    rintro ω ⟨hxe, hye⟩ n
    exact ls_energy_on_good_events (fun j => V j ω) (fun j => e j ω) (fun j => h j ω)
      (fun j => w j ω) v R₁ R₂ (fun j => hh0 j ω) (fun j => hV j ω) (fun j => hid j ω) hxe hye n
  have hmono := condExp_mono (m := F 0)
    ((integrable_const (1 : ℝ)).indicator (hE.inter hG)) ((integrable_const (1 : ℝ)).indicator hA)
    (ae_of_all μ fun ω => by
      by_cases hω : ω ∈ E ∩ G
      · simp only [Set.indicator_of_mem hω, Set.indicator_of_mem (hsub hω), le_refl]
      · simp only [Set.indicator_of_notMem hω]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have hn : η / 2 + η / 2 = η := by ring
  rw [hn] at hboth
  exact hboth.trans hmono

end GramCov.PredictableClock
