import LegacyPaper002.ConditionalMoment
import LegacyPaper002.ClassicalLS
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
namespace Paper002.Moment
variable {Ω : Type*}

theorem positive_moment_mono (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X Y : Ω → ℝ≥0∞) (hX : Measurable X) (hY : Measurable Y) (hXY : X ≤ᵐ[μ] Y) :
    positiveConditionalMoment m μ X ≤ᵐ[μ] positiveConditionalMoment m μ Y := by
  apply positive_moment_le_of_integrals m μ hm X _ hX (positive_moment_measurable m μ Y)
  intro S hS
  rw [positive_moment_set_integral m μ hm Y hY S hS]
  exact lintegral_mono_ae (ae_restrict_of_ae hXY)

theorem positive_moment_finset_sum {ι : Type*} (s : Finset ι)
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X : ι → Ω → ℝ≥0∞) (hX : ∀ i, Measurable (X i)) :
    positiveConditionalMoment m μ (fun ω => ∑ i ∈ s, X i ω) =ᵐ[μ]
      fun ω => ∑ i ∈ s, positiveConditionalMoment m μ (X i) ω := by
  apply positive_moment_unique m μ hm _ _ (Finset.measurable_sum s (fun i _ => hX i))
    (Finset.measurable_sum s (fun i _ => positive_moment_measurable m μ (X i)))
  intro S hS
  rw [lintegral_finset_sum _ (fun i _ => (positive_moment_measurable m μ (X i)).mono hm le_rfl),
    lintegral_finset_sum _ (fun i _ => hX i)]
  apply Finset.sum_congr rfl
  intro i _
  exact positive_moment_set_integral m μ hm (X i) (hX i) S hS

theorem euclidean_power_coordinate_bound {d : ℕ} (x : Vec d) (p : ℝ) (hp : 2 < p) :
    ‖WithLp.toLp 2 x‖ ^ p ≤ (d : ℝ) ^ (p / 2 - 1) * ∑ i : Fin d, |x i| ^ p := by
  have he : ‖WithLp.toLp 2 x‖ ^ p = (∑ i : Fin d, x i ^ 2) ^ (p / 2) := by
    rw [show (∑ i : Fin d, x i ^ 2) = ‖WithLp.toLp 2 x‖ ^ 2 from coordinate_square_euclidean x]
    rw [← Real.rpow_natCast_mul (norm_nonneg _) 2]
    congr 1
    norm_num <;> ring
  rw [he]
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.univ : Finset (Fin d))
    (f := fun i => x i ^ 2) (by linarith : 1 ≤ p / 2) (fun i _ => sq_nonneg (x i))
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have hr (i : Fin d) : (x i ^ 2) ^ (p / 2) = |x i| ^ p := by
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _) 2]
    congr 1
    norm_num <;> ring
  simpa only [hr] using h

theorem vector_supremum_power_bound {d : ℕ} (f : ℕ → Ω → Vec d) (p : ℝ) (hp : 2 < p) (ω : Ω) :
    (⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2 (f n ω)‖ ^ p)) ≤
      ENNReal.ofReal ((d : ℝ) ^ (p / 2 - 1)) *
        ∑ i : Fin d, ⨆ n : ℕ, ENNReal.ofReal (|f n ω i| ^ p) := by
  apply iSup_le
  intro n
  calc
    _ ≤ ENNReal.ofReal ((d : ℝ) ^ (p / 2 - 1) * ∑ i : Fin d, |f n ω i| ^ p) :=
      ENNReal.ofReal_le_ofReal (euclidean_power_coordinate_bound (f n ω) p hp)
    _ = ENNReal.ofReal ((d : ℝ) ^ (p / 2 - 1)) * ∑ i : Fin d, ENNReal.ofReal (|f n ω i| ^ p) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg d) _), ENNReal.ofReal_sum_of_nonneg]
      intro i _; exact Real.rpow_nonneg (abs_nonneg _) _
    _ ≤ _ := mul_le_mul_left' (Finset.sum_le_sum fun i _ => le_iSup (fun n => ENNReal.ofReal (|f n ω i| ^ p)) n) _

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

theorem coordinate_martingale [IsFiniteMeasure μ] {d : ℕ} {F : Filtration ℕ mΩ}
    {f : ℕ → Ω → Vec d} (hf : Martingale f F μ) (i : Fin d) :
    Martingale (fun n ω => f n ω i) F μ := by
  let T : (Vec d) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  apply martingale_of_setIntegral_eq_succ
    (fun n => T.continuous.comp_stronglyMeasurable (hf.stronglyMeasurable n))
    (fun n => T.integrable_comp (hf.integrable n))
  intro n S hS
  rw [T.integral_comp_comm (hf.integrable n).restrict,
    T.integral_comp_comm (hf.integrable (n + 1)).restrict]
  exact congrArg T (hf.setIntegral_eq (Nat.le_succ n) hS)

theorem euclidean_norm_measurable {d : ℕ} (X : Ω → Vec d) (hX : Measurable X) :
    Measurable (fun ω => ‖WithLp.toLp 2 (X ω)‖) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp hX).norm

theorem euclidean_coordinate_abs_le {d : ℕ} (x : Vec d) (i : Fin d) :
    |x i| ≤ ‖WithLp.toLp 2 x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 x) i

noncomputable def vectorConstant (d : ℕ) (p C₂ Cₛ : ℝ) : ℝ :=
  ((d : ℝ) ^ (p / 2 - 1) * d) * maximalConstant p C₂ Cₛ

theorem coordinatewise_random_budget_high_moment [IsFiniteMeasure μ] {d : ℕ} {F : Filtration ℕ mΩ}
    {f : ℕ → Ω → Vec d} {p : ℝ} (hp : 2 < p)
    (hf : ∀ i : Fin d, Martingale (fun n ω => f n ω i) F μ) (hzero : ∀ ω, f 0 ω = 0)
    (a : Ω → ℝ) (ha : Measurable[F 0] a)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Measurable (b n)) (hb0 : ∀ n ω, 0 ≤ b n ω)
    (hbudget : ∀ N ω, ∑ n ∈ Finset.range N, b n ω ≤ a ω)
    (C₂ Cₛ : ℝ) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hsecond : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (‖WithLp.toLp 2 (f (n + 1) ω - f n ω)‖ ^ 2)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (C₂ * b n ω))
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (‖WithLp.toLp 2 (f (n + 1) ω - f n ω)‖ ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (Cₛ * b n ω ^ (p / 2))) :
    positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2 (f n ω)‖ ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (vectorConstant d p C₂ Cₛ * a ω ^ (p / 2)) := by
  have hfm (n : ℕ) : Measurable (f n) := measurable_pi_lambda _ (fun i =>
    ((hf i).stronglyMeasurable n).measurable.mono (F.le n) le_rfl)
  have hdm (n : ℕ) : Measurable (fun ω => f (n + 1) ω - f n ω) := (hfm (n + 1)).sub (hfm n)
  have hdn (n : ℕ) := euclidean_norm_measurable _ (hdm n)
  have hsecondC (i : Fin d) (n : ℕ) : positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (increment (fun k ω => f k ω i) n ω ^ 2)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (C₂ * b n ω) := by
    have h := positive_moment_mono (F n) μ (F.le n) _ _
      (((measurable_pi_apply i).comp (hdm n)).pow_const 2).ennreal_ofReal
      ((hdn n).pow_const 2).ennreal_ofReal (ae_of_all μ fun ω => ENNReal.ofReal_le_ofReal (by
        have hc := euclidean_coordinate_abs_le (f (n + 1) ω - f n ω) i
        have hs := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hc
        simpa only [sq_abs, Pi.sub_apply] using hs))
    exact h.trans (hsecond n)
  have hhighC (i : Fin d) (n : ℕ) : positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|increment (fun k ω => f k ω i) n ω| ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (Cₛ * b n ω ^ (p / 2)) := by
    have h := positive_moment_mono (F n) μ (F.le n) _ _
      ((continuous_abs.measurable.comp ((measurable_pi_apply i).comp (hdm n))).pow_const p).ennreal_ofReal
      ((hdn n).pow_const p).ennreal_ofReal (ae_of_all μ fun ω => ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (abs_nonneg _) (euclidean_coordinate_abs_le (f (n + 1) ω - f n ω) i) (by linarith)))
    exact h.trans (hhigh n)
  have hc (i : Fin d) := conditional_random_budget_high_moment hp (hf i)
    (fun ω => congrFun (hzero ω) i) a ha b hb hb0 hbudget C₂ Cₛ hC₂ hCₛ (hsecondC i) (hhighC i)
  let X : Fin d → Ω → ℝ≥0∞ := fun i ω => ⨆ n : ℕ, ENNReal.ofReal (|f n ω i| ^ p)
  let D := ENNReal.ofReal ((d : ℝ) ^ (p / 2 - 1))
  have hX (i : Fin d) : Measurable (X i) := Measurable.iSup fun n =>
    ((continuous_abs.measurable.comp ((measurable_pi_apply i).comp (hfm n))).pow_const p).ennreal_ofReal
  have hV : Measurable (fun ω => ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2 (f n ω)‖ ^ p)) :=
    Measurable.iSup fun n => ((euclidean_norm_measurable _ (hfm n)).pow_const p).ennreal_ofReal
  have hSum := positive_moment_finset_sum (Finset.univ : Finset (Fin d)) (F 0) μ (F.le 0) X hX
  have hPull := positive_moment_pullout (F 0) μ (F.le 0) (fun ω => ∑ i : Fin d, X i ω) (fun _ => D)
    (Finset.measurable_sum _ (fun i _ => hX i)) measurable_const
  have hMono := positive_moment_mono (F 0) μ (F.le 0) _ _ hV
    (measurable_const.mul (Finset.measurable_sum _ (fun i _ => hX i)))
    (ae_of_all μ (vector_supremum_power_bound f p hp))
  have hAll := ae_all_iff.mpr hc
  filter_upwards [hSum, hPull, hMono, hAll] with ω hs hpull hm hc
  rw [hpull, hs] at hm
  have hs' : (∑ i : Fin d, positiveConditionalMoment (F 0) μ (X i) ω) ≤
      ∑ _i : Fin d, ENNReal.ofReal (maximalConstant p C₂ Cₛ * a ω ^ (p / 2)) :=
    Finset.sum_le_sum (fun i _ => hc i)
  have h := hm.trans (mul_le_mul_left' hs' D)
  have he : D * ∑ _i : Fin d, ENNReal.ofReal (maximalConstant p C₂ Cₛ * a ω ^ (p / 2)) =
      ENNReal.ofReal (vectorConstant d p C₂ Cₛ * a ω ^ (p / 2)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, D]
    rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg d) _)]
    congr 1; dsimp [vectorConstant]; ring
  exact h.trans_eq he

theorem vector_random_budget_high_moment [IsFiniteMeasure μ] {d : ℕ} {F : Filtration ℕ mΩ}
    {f : ℕ → Ω → Vec d} {p : ℝ} (hp : 2 < p)
    (hf : Martingale f F μ) (hzero : ∀ ω, f 0 ω = 0)
    (a : Ω → ℝ) (ha : Measurable[F 0] a)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Measurable (b n)) (hb0 : ∀ n ω, 0 ≤ b n ω)
    (hbudget : ∀ N ω, ∑ n ∈ Finset.range N, b n ω ≤ a ω)
    (C₂ Cₛ : ℝ) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hsecond : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (‖WithLp.toLp 2 (f (n + 1) ω - f n ω)‖ ^ 2)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (C₂ * b n ω))
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (‖WithLp.toLp 2 (f (n + 1) ω - f n ω)‖ ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (Cₛ * b n ω ^ (p / 2))) :
    positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2 (f n ω)‖ ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (vectorConstant d p C₂ Cₛ * a ω ^ (p / 2)) := by
  exact coordinatewise_random_budget_high_moment hp (fun i => coordinate_martingale hf i)
    hzero a ha b hb hb0 hbudget C₂ Cₛ hC₂ hCₛ hsecond hhigh

end Paper002.Moment
