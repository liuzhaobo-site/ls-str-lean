import LegacyPaper002.DoobLp
import LegacyPaper002.NoiseReplacement
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
open Real Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace Paper002.Moment

theorem gradient_derivative (q x : ℝ) (hq : 0 < q) :
    HasDerivAt (fun t : ℝ => |t| ^ q * t) ((q + 1) * |x| ^ q) x := by
  by_cases hx : x = 0
  · subst x
    simp only [abs_zero, Real.zero_rpow hq.ne', mul_zero]
    apply hasDerivAt_iff_tendsto_slope.mpr
    have hc : ContinuousAt (fun t : ℝ => |t| ^ q) 0 :=
      continuous_abs.continuousAt.rpow_const (Or.inr hq.le)
    have hl : Tendsto (fun t : ℝ => |t| ^ q) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero, Real.zero_rpow hq.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp only [slope, vsub_eq_sub, sub_zero, abs_zero, Real.zero_rpow hq.ne', mul_zero, smul_eq_mul]
    field_simp
  · have ha : 0 < |x| := abs_pos.mpr hx
    have hp : |x| ^ (q - 1) * |x| = |x| ^ q := by
      rw [← Real.rpow_add_one ha.ne']; congr 1; ring
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have h := ((hasDerivAt_abs_neg hneg).rpow_const (p := q) (Or.inl ha.ne')).mul (hasDerivAt_id x)
      convert h using 1
      rw [abs_of_neg hneg] at hp
      dsimp
      rw [abs_of_neg hneg]
      nlinarith [hp]
    · have h := ((hasDerivAt_abs_pos hpos).rpow_const (p := q) (Or.inl ha.ne')).mul (hasDerivAt_id x)
      convert h using 1
      rw [abs_of_pos hpos] at hp
      dsimp
      rw [abs_of_pos hpos]
      nlinarith [hp]

theorem power_taylor_bound (p x y : ℝ) (hp : 2 < p) :
    |x + y| ^ p ≤ |x| ^ p + p * |x| ^ (p - 2) * x * y +
      (p * (p - 1) * (|x| + |y|) ^ (p - 2)) * y ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  let g : ℝ → ℝ := fun t => p * |x + t * y| ^ (p - 2) * (x + t * y) * y
  let C := p * (p - 1) * (|x| + |y|) ^ (p - 2) * y ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ha (t : ℝ) : HasDerivAt (fun t : ℝ => x + t * y) y t := by
    simpa using ((hasDerivAt_id t).mul_const y).const_add x
  have hg (t : ℝ) : HasDerivAt g
      (p * (p - 1) * |x + t * y| ^ (p - 2) * y ^ 2) t := by
    have h := (((gradient_derivative (p - 2) (x + t * y) (by linarith)).const_mul p).comp t (ha t)).mul_const y
    convert h using 1
    · funext u; dsimp [g, Function.comp_def]; ring
    · ring
  have hb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖p * (p - 1) * |x + t * y| ^ (p - 2) * y ^ 2‖ ≤ C := by
    have hab : |x + t * y| ≤ |x| + |y| := by
      calc
        |x + t * y| ≤ |x| + |t * y| := abs_add_le _ _
        _ ≤ |x| + |y| := by
          rw [abs_mul]
          have ht' : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
          nlinarith [abs_nonneg y]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp [C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hab hp2.le) (mul_nonneg hp0.le hp1.le)) (sq_nonneg y)
  have hgs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖g t - g 0‖ ≤ C := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u (_ : u ∈ Icc (0 : ℝ) 1) => (hg u).hasDerivWithinAt) hb t ht
    exact h.trans (by nlinarith [ht.2])
  have hr := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => |x + t * y| ^ p - g 0 * t)
    (f' := fun t => g t - g 0)
    (fun t (_ : t ∈ Icc (0 : ℝ) 1) => by
      have h := ((hasDerivAt_abs_rpow (x + t * y) (by linarith : 1 < p)).comp t (ha t)).sub
        ((hasDerivAt_id t).const_mul (g 0))
      simpa [g, mul_assoc] using h.hasDerivWithinAt)
    (fun t ht => hgs t (Ico_subset_Icc_self ht))
  have hh := le_abs_self ((|x + 1 * y| ^ p - g 0 * 1) - (|x + 0 * y| ^ p - g 0 * 0))
  rw [Real.norm_eq_abs] at hr
  dsimp [g, C] at hr hh
  simp only [one_mul, zero_mul, add_zero, mul_one] at hr hh
  linarith

theorem sum_power_bound (a b q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  rcases le_total a b with hab | hba
  · calc
      (a + b) ^ q ≤ (2 * b) ^ q := Real.rpow_le_rpow (by positivity) (by linarith) hq
      _ = 2 ^ q * b ^ q := Real.mul_rpow (by norm_num) hb
      _ ≤ 2 ^ q * (a ^ q + b ^ q) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.rpow_nonneg ha _)) (Real.rpow_nonneg (by norm_num) _)
  · calc
      (a + b) ^ q ≤ (2 * a) ^ q := Real.rpow_le_rpow (by positivity) (by linarith) hq
      _ = 2 ^ q * a ^ q := Real.mul_rpow (by norm_num) ha
      _ ≤ 2 ^ q * (a ^ q + b ^ q) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.rpow_nonneg hb _)) (Real.rpow_nonneg (by norm_num) _)

noncomputable def taylorConstant (p : ℝ) : ℝ := p * (p - 1) * 2 ^ (p - 2)

theorem taylor_constant_pos (p : ℝ) (hp : 2 < p) : 0 < taylorConstant p := by
  dsimp [taylorConstant]
  exact mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (by norm_num) _)

theorem power_taylor_separated (p x y : ℝ) (hp : 2 < p) :
    |x + y| ^ p ≤ |x| ^ p + p * |x| ^ (p - 2) * x * y +
      taylorConstant p * (|x| ^ (p - 2) * y ^ 2 + |y| ^ p) := by
  have h := power_taylor_bound p x y hp
  have hs := sum_power_bound |x| |y| (p - 2) (abs_nonneg x) (abs_nonneg y) (by linarith)
  have he : |y| ^ (p - 2) * y ^ 2 = |y| ^ p := by
    rw [← sq_abs, ← Real.rpow_add_natCast' (abs_nonneg y) (by linarith : p - 2 + (2 : ℕ) ≠ 0)]
    congr 1; norm_num
  have hmul := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (mul_nonneg (by linarith : 0 ≤ p) (by linarith : 0 ≤ p - 1)) (sq_nonneg y))
  have hex : p * (p - 1) * y ^ 2 * (2 ^ (p - 2) * (|x| ^ (p - 2) + |y| ^ (p - 2))) =
      taylorConstant p * (|x| ^ (p - 2) * y ^ 2 + |y| ^ p) := by
    rw [← he]; dsimp [taylorConstant]; ring
  rw [hex] at hmul
  nlinarith [h, hmul]

theorem mixed_power_bound (a b q r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 0 < q) (hr : 0 < r) : a ^ q * b ^ r ≤ a ^ (q + r) + b ^ (q + r) := by
  rcases le_total a b with hab | hba
  · have h := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hab hq.le) (Real.rpow_nonneg hb r)
    rw [← Real.rpow_add' hb (by linarith : q + r ≠ 0)] at h
    exact h.trans (le_add_of_nonneg_left (Real.rpow_nonneg ha _))
  · have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hba hr.le) (Real.rpow_nonneg ha q)
    rw [← Real.rpow_add' ha (by linarith : q + r ≠ 0)] at h
    exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg hb _))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

theorem absolute_power_integrable {p : ℝ} (hp : 0 < p) {U : Ω → ℝ}
    (hU : MemLp U (ENNReal.ofReal p) μ) : Integrable (fun ω => |U ω| ^ p) μ := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
    hU.integrable_norm_rpow (by simp [hp]) ENNReal.ofReal_ne_top

theorem mixed_power_integrable {q r : ℝ} (hq : 0 < q) (hr : 0 < r) {U X : Ω → ℝ}
    (hU : MemLp U (ENNReal.ofReal (q + r)) μ)
    (hX : MemLp X (ENNReal.ofReal (q + r)) μ) :
    Integrable (fun ω => |U ω| ^ q * |X ω| ^ r) μ := by
  apply ((absolute_power_integrable (by linarith) hU).add
    (absolute_power_integrable (by linarith) hX)).mono'
  · exact ((hU.aestronglyMeasurable.norm.aemeasurable.pow_const q).mul
      (hX.aestronglyMeasurable.norm.aemeasurable.pow_const r)).aestronglyMeasurable
  · filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mixed_power_bound _ _ q r (abs_nonneg _) (abs_nonneg _) hq hr

theorem predictable_zero_integral (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)] (W X : Ω → ℝ) (hW : StronglyMeasurable[m] W)
    (hWX : Integrable (W * X) μ) (hX : Integrable X μ)
    (hmean : μ[X | m] =ᵐ[μ] fun _ => 0) : ∫ ω, W ω * X ω ∂μ = 0 := by
  have he : μ[W * X | m] =ᵐ[μ] fun _ => 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hW hWX hX, hmean] with ω he hm
    simpa only [Pi.mul_apply, hm, mul_zero] using he
  have hi := integral_congr_ae he
  rw [integral_condExp hm, integral_zero] at hi
  exact hi

theorem predictable_integral_bound (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)] (W X B : Ω → ℝ) (hW : StronglyMeasurable[m] W)
    (hW0 : ∀ᵐ ω ∂μ, 0 ≤ W ω) (hWX : Integrable (W * X) μ) (hX : Integrable X μ)
    (hWB : Integrable (W * B) μ) (hbound : μ[X | m] ≤ᵐ[μ] B) :
    ∫ ω, W ω * X ω ∂μ ≤ ∫ ω, W ω * B ω ∂μ := by
  have hp := condExp_mul_of_stronglyMeasurable_left hW hWX hX
  have hi : Integrable (W * μ[X | m]) μ := integrable_condExp.congr hp
  have he : (∫ ω, W ω * X ω ∂μ) = ∫ ω, W ω * (μ[X | m]) ω ∂μ := by
    have h := integral_congr_ae hp
    rw [integral_condExp hm] at h
    exact h
  rw [he]
  apply integral_mono_ae hi hWB
  filter_upwards [hW0, hbound] with ω hw hb
  exact mul_le_mul_of_nonneg_left hb hw

theorem gradient_cross_integrable {p : ℝ} (hp : 2 < p) {U X : Ω → ℝ}
    (hU : MemLp U (ENNReal.ofReal p) μ) (hX : MemLp X (ENNReal.ofReal p) μ) :
    Integrable (fun ω => |U ω| ^ (p - 2) * U ω * X ω) μ := by
  have hm : Integrable (fun ω => |U ω| ^ (p - 1) * |X ω| ^ (1 : ℝ)) μ := by
    apply mixed_power_integrable (by linarith) (by norm_num)
    · simpa using hU
    · simpa using hX
  apply hm.mono'
  · exact (((hU.aestronglyMeasurable.norm.aemeasurable.pow_const (p - 2)).mul
      hU.aestronglyMeasurable.aemeasurable).mul hX.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  · filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.rpow_one]
    rw [← Real.rpow_add_one' (abs_nonneg _) (by linarith : p - 2 + 1 ≠ 0)]
    have he : p - 2 + 1 = p - 1 := by ring
    rw [he]

theorem martingale_power_step [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    {p : ℝ} (hp : 2 < p) (U X : Ω → ℝ) (hUm : Measurable[m] U)
    (hU : MemLp U (ENNReal.ofReal p) μ) (hX : MemLp X (ENNReal.ofReal p) μ)
    (hmean : μ[X | m] =ᵐ[μ] fun _ => 0) :
    (∫ ω, |U ω + X ω| ^ p ∂μ) ≤ (∫ ω, |U ω| ^ p ∂μ) +
      taylorConstant p * ((∫ ω, |U ω| ^ (p - 2) * X ω ^ 2 ∂μ) +
        ∫ ω, |X ω| ^ p ∂μ) := by
  letI : MeasurableSpace Ω := mΩ
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  have hUi := absolute_power_integrable (μ := μ) (by linarith) hU
  have hXi := absolute_power_integrable (μ := μ) (by linarith) hX
  have hsum := absolute_power_integrable (μ := μ) (by linarith : 0 < p) (hU.add hX)
  have hcross := gradient_cross_integrable (μ := μ) hp hU hX
  have hquad : Integrable (fun ω => |U ω| ^ (p - 2) * X ω ^ 2) μ := by
    have h := mixed_power_integrable (μ := μ) (q := p - 2) (r := 2) (by linarith) (by norm_num)
      (U := U) (X := X) (by simpa using hU) (by simpa using hX)
    simpa only [Real.rpow_two, sq_abs] using h
  have hz : (∫ ω, |U ω| ^ (p - 2) * U ω * X ω ∂μ) = 0 := by
    exact predictable_zero_integral m hm _ X
      ((((continuous_abs.measurable.comp hUm).pow_const (p - 2)).mul hUm).stronglyMeasurable)
      hcross (hX.integrable h1) hmean
  have hr := integral_mono_ae hsum
    ((hUi.add (hcross.const_mul p)).add ((hquad.add hXi).const_mul (taylorConstant p)))
    (ae_of_all μ fun ω => by
      simpa only [Pi.add_apply, Pi.mul_apply, mul_assoc] using power_taylor_separated p (U ω) (X ω) hp)
  have he1 := integral_add (hUi.add (hcross.const_mul p)) ((hquad.add hXi).const_mul (taylorConstant p))
  have he2 := integral_add hUi (hcross.const_mul p)
  dsimp only [Pi.add_apply, Pi.mul_apply] at he1 he2
  dsimp only [Pi.add_apply, Pi.mul_apply] at hr
  rw [he1, he2, integral_const_mul, hz, mul_zero, add_zero,
    integral_const_mul, integral_add hquad hXi] at hr
  exact hr

theorem lower_power_absorption (p x R : ℝ) (hp : 2 < p) (hx : 0 ≤ x) (hR : 0 < R) :
    x ^ (p - 2) ≤ R ^ (p - 2) + x ^ p / R ^ 2 := by
  have hq : 0 < p - 2 := by linarith
  rcases le_total x R with hxR | hRx
  · exact (Real.rpow_le_rpow hx hxR hq.le).trans (le_add_of_nonneg_right (by positivity))
  · have he : x ^ (p - 2) * x ^ (2 : ℕ) = x ^ p := by
      rw [← Real.rpow_add_natCast' hx (by linarith : p - 2 + (2 : ℕ) ≠ 0)]
      congr 1; norm_num
    have hs : R ^ 2 ≤ x ^ 2 := by nlinarith
    have hh : x ^ (p - 2) ≤ x ^ p / R ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
      rw [← he]
      exact mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hx _)
    exact hh.trans (le_add_of_nonneg_left (Real.rpow_nonneg hR.le _))

theorem maximal_power_integrable [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 1 < p) (hf : Martingale f F μ) (N : ℕ)
    (hLp : MemLp (f N) (ENNReal.ofReal p) μ) :
    Integrable (fun ω => (Doob.runMax (fun n ω => |f n ω|) N ω) ^ p) μ := by
  have hsub := Doob.absolute_martingale_submartingale hf
  have hn : ∀ n ω, 0 ≤ |f n ω| := fun n ω => abs_nonneg _
  have hi := absolute_power_integrable (by linarith : 0 < p) hLp
  have he := ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all μ fun ω => Real.rpow_nonneg (abs_nonneg _) p)
  have hfin := Doob.runMax_pow_lintegral_lt_top hsub hn hp N (by
    rw [← he]; exact ENNReal.ofReal_lt_top)
  refine ⟨((Doob.runMax_measurable hsub N).pow_const p).aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all μ fun ω =>
    Real.rpow_nonneg (Doob.runMax_nonneg hn N ω) p)).mpr hfin

theorem real_doob_moment [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 1 < p) (hf : Martingale f F μ) (N : ℕ)
    (hLp : MemLp (f N) (ENNReal.ofReal p) μ) :
    (∫ ω, (Doob.runMax (fun n ω => |f n ω|) N ω) ^ p ∂μ) ≤
      (p / (p - 1)) ^ p * ∫ ω, |f N ω| ^ p ∂μ := by
  have hi := maximal_power_integrable hp hf N hLp
  have ht := absolute_power_integrable (by linarith : 0 < p) hLp
  have he1 := ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all μ fun ω => Real.rpow_nonneg (Doob.runMax_nonneg (fun n ω => abs_nonneg (f n ω)) N ω) p)
  have he2 := ofReal_integral_eq_lintegral_ofReal ht
    (ae_of_all μ fun ω => Real.rpow_nonneg (abs_nonneg _) p)
  have hc : 0 ≤ (p / (p - 1)) ^ p := Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have h := Doob.martingale_max_moment hf hp N
  rw [← he1, ← he2, ← ENNReal.ofReal_mul hc] at h
  have hr : 0 ≤ (p / (p - 1)) ^ p * ∫ ω, |f N ω| ^ p ∂μ :=
    mul_nonneg hc (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p)
  exact (ENNReal.ofReal_le_ofReal_iff hr).mp h

noncomputable def increment (f : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ := fun ω => f (n + 1) ω - f n ω

theorem increment_mean [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    (hf : Martingale f F μ) (n : ℕ) : μ[increment f n | F n] =ᵐ[μ] fun _ => 0 := by
  filter_upwards [condExp_sub (hf.integrable (n + 1)) (hf.integrable n) (F n),
    hf.condExp_ae_eq (Nat.le_succ n),
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (F.le n) (hf.stronglyMeasurable n) (hf.integrable n))]
      with ω hs he hn
  change (μ[increment f n | F n]) ω = (μ[f (n + 1) | F n]) ω - (μ[f n | F n]) ω at hs
  rw [hs, he, hn, sub_self]

theorem lower_moment_integrable [IsFiniteMeasure μ] {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    {U : Ω → ℝ} (hU : MemLp U (ENNReal.ofReal p) μ) : Integrable (fun ω => |U ω| ^ q) μ := by
  exact absolute_power_integrable hq (hU.mono_exponent (ENNReal.ofReal_le_ofReal hqp))

theorem bounded_predictable_product [IsFiniteMeasure μ] {U b : Ω → ℝ}
    (hU : Integrable U μ) (hb : Measurable b) (hU0 : ∀ ω, 0 ≤ U ω)
    (hb0 : ∀ ω, 0 ≤ b ω) (hb1 : ∀ ω, b ω ≤ 1) : Integrable (U * b) μ := by
  apply hU.mono' (hU.aestronglyMeasurable.mul hb.aestronglyMeasurable)
  filter_upwards with ω
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hU0 ω) (hb0 ω))]
  exact (mul_le_mul_of_nonneg_left (hb1 ω) (hU0 ω)).trans_eq (mul_one _)

theorem terminal_taylor_sum [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 2 < p) (hf : Martingale f F μ)
    (hLp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (N : ℕ) :
    (∫ ω, |f N ω| ^ p ∂μ) ≤ (∫ ω, |f 0 ω| ^ p ∂μ) + taylorConstant p *
      ∑ n ∈ Finset.range N, ((∫ ω, |f n ω| ^ (p - 2) * increment f n ω ^ 2 ∂μ) +
        ∫ ω, |increment f n ω| ^ p ∂μ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := martingale_power_step (F N) (F.le N) hp (f N) (increment f N)
      (hf.stronglyMeasurable N).measurable (hLp N) ((hLp (N + 1)).sub (hLp N)) (increment_mean hf N)
    have he : (fun ω => f N ω + increment f N ω) = f (N + 1) := by
      funext ω; dsimp [increment]; ring
    simp_rw [show ∀ ω, f N ω + increment f N ω = f (N + 1) ω from fun ω => congrFun he ω] at h
    have hh := h.trans (add_le_add_right ih _)
    rw [Finset.sum_range_succ]
    nlinarith only [hh]

theorem predictable_square_bound [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 2 < p) (hf : Martingale f F μ) (n : ℕ) (b : Ω → ℝ) (C₂ : ℝ)
    (hb : Measurable b) (hb0 : ∀ ω, 0 ≤ b ω) (hb1 : ∀ ω, b ω ≤ 1)
    (hLp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ)
    (hbound : μ[(fun ω => increment f n ω ^ 2) | F n] ≤ᵐ[μ] fun ω => C₂ * b ω) :
    (∫ ω, |f n ω| ^ (p - 2) * increment f n ω ^ 2 ∂μ) ≤
      C₂ * ∫ ω, |f n ω| ^ (p - 2) * b ω ∂μ := by
  have hX : MemLp (increment f n) (ENNReal.ofReal p) μ := (hLp (n + 1)).sub (hLp n)
  have hw := lower_moment_integrable (q := p - 2) (by linarith) (by linarith) (hLp n)
  have hwb := bounded_predictable_product hw hb (fun ω => Real.rpow_nonneg (abs_nonneg _) _) hb0 hb1
  have hx2 : Integrable (fun ω => increment f n ω ^ 2) μ := by
    apply MemLp.integrable_sq
    apply hX.mono_exponent
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ p by linarith)
  have hmix : Integrable (fun ω => |f n ω| ^ (p - 2) * increment f n ω ^ 2) μ := by
    have h := mixed_power_integrable (q := p - 2) (r := 2) (by linarith) (by norm_num)
      (U := f n) (X := increment f n) (by simpa using hLp n) (by simpa using hX)
    simpa only [Real.rpow_two, sq_abs] using h
  have h := predictable_integral_bound (F n) (F.le n)
    (fun ω => |f n ω| ^ (p - 2)) (fun ω => increment f n ω ^ 2) (fun ω => C₂ * b ω)
    (((continuous_abs.measurable.comp (hf.stronglyMeasurable n).measurable).pow_const (p - 2)).stronglyMeasurable)
    (ae_of_all μ fun ω => Real.rpow_nonneg (abs_nonneg _) _) hmix hx2
    (by
      convert hwb.const_mul C₂ using 1
      funext ω; dsimp; ring) hbound
  have he : (∫ ω, |f n ω| ^ (p - 2) * (C₂ * b ω) ∂μ) =
      C₂ * ∫ ω, |f n ω| ^ (p - 2) * b ω ∂μ := by
    simp_rw [mul_left_comm (|f n _| ^ (p - 2)) C₂]
    exact integral_const_mul _ _
  exact h.trans_eq he

theorem increment_power_bound [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 2 < p) (n : ℕ) (b : Ω → ℝ) (Cₛ : ℝ) (hC : 0 ≤ Cₛ)
    (hb : Measurable b) (hb0 : ∀ ω, 0 ≤ b ω) (hb1 : ∀ ω, b ω ≤ 1)
    (hLp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ)
    (hbound : μ[(fun ω => |increment f n ω| ^ p) | F n] ≤ᵐ[μ] fun ω => Cₛ * b ω ^ (p / 2)) :
    (∫ ω, |increment f n ω| ^ p ∂μ) ≤ Cₛ * ∫ ω, b ω ∂μ := by
  have hbI : Integrable b μ := by
    have h := bounded_predictable_product (μ := μ) (integrable_const (1 : ℝ)) hb (fun _ => zero_le_one) hb0 hb1
    convert h using 1
    funext ω; simp
  have h := integral_mono_ae (integrable_condExp (μ := μ) (m := F n)) (hbI.const_mul Cₛ) (by
    filter_upwards [hbound] with ω hw
    exact hw.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_le_one (hb0 ω) (hb1 ω) (by linarith : 1 ≤ p / 2)) hC))
  rw [integral_condExp (F.le n), integral_const_mul] at h
  exact h

theorem maximal_lower_power_bound [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 2 < p) (hf : Martingale f F μ) (N : ℕ)
    (hLp : MemLp (f N) (ENNReal.ofReal p) μ) (R : ℝ) (hR : 0 < R) :
    Integrable (fun ω => (Doob.runMax (fun n ω => |f n ω|) N ω) ^ (p - 2)) μ ∧
    (∫ ω, (Doob.runMax (fun n ω => |f n ω|) N ω) ^ (p - 2) ∂μ) ≤
      R ^ (p - 2) * μ.real Set.univ +
        (∫ ω, (Doob.runMax (fun n ω => |f n ω|) N ω) ^ p ∂μ) / R ^ 2 := by
  have hi := maximal_power_integrable (by linarith : 1 < p) hf N hLp
  have hM := Doob.runMax_measurable (Doob.absolute_martingale_submartingale hf) N
  have h0 := Doob.runMax_nonneg (fun n ω => abs_nonneg (f n ω)) N
  have hdom := (integrable_const (R ^ (p - 2))).add (hi.div_const (R ^ 2))
  have hq : Integrable (fun ω => (Doob.runMax (fun n ω => |f n ω|) N ω) ^ (p - 2)) μ := by
    apply hdom.mono' (hM.pow_const (p - 2)).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (h0 ω) _)]
    exact lower_power_absorption p _ R hp (h0 ω) hR
  refine ⟨hq, ?_⟩
  have h := integral_mono_ae hq hdom (ae_of_all μ fun ω => lower_power_absorption p _ R hp (h0 ω) hR)
  dsimp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) (hi.div_const _), integral_const, integral_div] at h
  simpa only [smul_eq_mul, mul_comm] using h

omit mΩ in
theorem weighted_prefix_bound {f : ℕ → Ω → ℝ}
    (b : ℕ → Ω → ℝ) (q C₂ Cₛ : ℝ) (hq : 0 ≤ q) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hb0 : ∀ n ω, 0 ≤ b n ω) (N : ℕ) (ω : Ω)
    (hbudget : ∑ n ∈ Finset.range N, b n ω ≤ 1) :
    (∑ n ∈ Finset.range N, (C₂ * |f n ω| ^ q + Cₛ) * b n ω) ≤
      C₂ * (Doob.runMax (fun n ω => |f n ω|) N ω) ^ q + Cₛ := by
  let V := Doob.runMax (fun n ω => |f n ω|) N ω
  have hv : 0 ≤ V := Doob.runMax_nonneg (fun n ω => abs_nonneg (f n ω)) N ω
  have hK : 0 ≤ C₂ * V ^ q + Cₛ := by positivity
  calc
    _ ≤ ∑ n ∈ Finset.range N, (C₂ * V ^ q + Cₛ) * b n ω := by
      apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_right _ (hb0 n ω)
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ hC₂
      apply Real.rpow_le_rpow (abs_nonneg _) _ hq
      exact Finset.le_sup' (fun k => |f k ω|) (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hn)))
    _ = (C₂ * V ^ q + Cₛ) * ∑ n ∈ Finset.range N, b n ω := by rw [Finset.mul_sum]
    _ ≤ (C₂ * V ^ q + Cₛ) * 1 := mul_le_mul_of_nonneg_left hbudget hK
    _ = _ := mul_one _

theorem terminal_energy_bound [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 2 < p) (hf : Martingale f F μ)
    (hLp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Measurable (b n)) (hb0 : ∀ n ω, 0 ≤ b n ω)
    (hbudget : ∀ N ω, ∑ n ∈ Finset.range N, b n ω ≤ 1)
    (C₂ Cₛ : ℝ) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hsecond : ∀ n, μ[(fun ω => increment f n ω ^ 2) | F n] ≤ᵐ[μ] fun ω => C₂ * b n ω)
    (hhigh : ∀ n, μ[(fun ω => |increment f n ω| ^ p) | F n] ≤ᵐ[μ] fun ω => Cₛ * b n ω ^ (p / 2))
    (N : ℕ) :
    (∫ ω, |f N ω| ^ p ∂μ) ≤ (∫ ω, |f 0 ω| ^ p ∂μ) + taylorConstant p *
      (C₂ * (∫ ω, (Doob.runMax (fun n ω => |f n ω|) N ω) ^ (p - 2) ∂μ) + Cₛ * μ.real Set.univ) := by
  have hb1 (n : ℕ) (ω : Ω) : b n ω ≤ 1 := by
    exact (Finset.single_le_sum (fun j (_ : j ∈ Finset.range (n + 1)) => hb0 j ω)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (hbudget (n + 1) ω)
  have hbI (n : ℕ) : Integrable (b n) μ := by
    have h := bounded_predictable_product (μ := μ) (integrable_const (1 : ℝ)) (hb n)
      (fun _ => zero_le_one) (hb0 n) (hb1 n)
    convert h using 1
    funext ω; simp
  let T : ℕ → Ω → ℝ := fun n ω => (C₂ * |f n ω| ^ (p - 2) + Cₛ) * b n ω
  have hwI (n : ℕ) : Integrable (fun ω => |f n ω| ^ (p - 2) * b n ω) μ :=
    bounded_predictable_product (lower_moment_integrable (by linarith : 0 < p - 2) (by linarith) (hLp n))
      (hb n) (fun ω => Real.rpow_nonneg (abs_nonneg _) _) (hb0 n) (hb1 n)
  have hTI (n : ℕ) : Integrable (T n) μ := by
    convert ((hwI n).const_mul C₂).add ((hbI n).const_mul Cₛ) using 1
    funext ω; dsimp [T]; ring
  have hlocal (n : ℕ) :
      (∫ ω, |f n ω| ^ (p - 2) * increment f n ω ^ 2 ∂μ) +
        (∫ ω, |increment f n ω| ^ p ∂μ) ≤ ∫ ω, T n ω ∂μ := by
    have hs := predictable_square_bound hp hf n (b n) C₂ (hb n) (hb0 n) (hb1 n) hLp (hsecond n)
    have hh := increment_power_bound hp n (b n) Cₛ hCₛ (hb n) (hb0 n) (hb1 n) hLp (hhigh n)
    have he : (∫ ω, T n ω ∂μ) = C₂ * (∫ ω, |f n ω| ^ (p - 2) * b n ω ∂μ) + Cₛ * ∫ ω, b n ω ∂μ := by
      have hfun : T n = (fun ω => C₂ * (|f n ω| ^ (p - 2) * b n ω)) + (fun ω => Cₛ * b n ω) := by
        funext ω; dsimp [T]; ring
      rw [hfun]
      have he := integral_add ((hwI n).const_mul C₂) ((hbI n).const_mul Cₛ)
      dsimp only [Pi.add_apply] at he ⊢
      rw [he, integral_const_mul, integral_const_mul]
    rw [he]
    exact add_le_add hs hh
  have hmax := (maximal_lower_power_bound hp hf N (hLp N) 1 zero_lt_one).1
  have henv : Integrable (fun ω => C₂ * (Doob.runMax (fun n ω => |f n ω|) N ω) ^ (p - 2) + Cₛ) μ :=
    (hmax.const_mul C₂).add (integrable_const Cₛ)
  have hs : (∑ n ∈ Finset.range N, ∫ ω, T n ω ∂μ) ≤
      C₂ * (∫ ω, (Doob.runMax (fun n ω => |f n ω|) N ω) ^ (p - 2) ∂μ) + Cₛ * μ.real Set.univ := by
    rw [← integral_finset_sum (Finset.range N) (fun n _ => hTI n)]
    have h := integral_mono_ae (integrable_finset_sum _ (fun n _ => hTI n)) henv
      (ae_of_all μ fun ω => weighted_prefix_bound b (p - 2) C₂ Cₛ (by linarith) hC₂ hCₛ hb0 N ω (hbudget N ω))
    have he := integral_add (hmax.const_mul C₂) (integrable_const Cₛ)
    simp only [Pi.add_apply] at he
    rw [he, integral_const_mul, integral_const] at h
    simpa only [smul_eq_mul, mul_comm] using h
  have ht := terminal_taylor_sum hp hf hLp N
  have hsum := Finset.sum_le_sum (fun n (_ : n ∈ Finset.range N) => hlocal n)
  exact ht.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (hsum.trans hs) (taylor_constant_pos p hp).le) _)

noncomputable def terminalConstant (p C₂ Cₛ : ℝ) : ℝ :=
  let A := taylorConstant p * C₂
  let D := (p / (p - 1)) ^ p
  1 + 2 * (A * (1 + 2 * A * D) ^ (p - 2) + taylorConstant p * Cₛ)

theorem unit_budget_terminal_moment [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 2 < p) (hf : Martingale f F μ)
    (hLp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (hzero : ∀ ω, f 0 ω = 0)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Measurable (b n)) (hb0 : ∀ n ω, 0 ≤ b n ω)
    (hbudget : ∀ N ω, ∑ n ∈ Finset.range N, b n ω ≤ 1)
    (C₂ Cₛ : ℝ) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hsecond : ∀ n, μ[(fun ω => increment f n ω ^ 2) | F n] ≤ᵐ[μ] fun ω => C₂ * b n ω)
    (hhigh : ∀ n, μ[(fun ω => |increment f n ω| ^ p) | F n] ≤ᵐ[μ] fun ω => Cₛ * b n ω ^ (p / 2))
    (N : ℕ) : (∫ ω, |f N ω| ^ p ∂μ) ≤ terminalConstant p C₂ Cₛ * μ.real Set.univ := by
  let A := taylorConstant p * C₂
  let D := (p / (p - 1)) ^ p
  let R := 1 + 2 * A * D
  let B := ∫ ω, |f N ω| ^ p ∂μ
  let Q := ∫ ω, (Doob.runMax (fun n ω => |f n ω|) N ω) ^ (p - 2) ∂μ
  have hA : 0 ≤ A := mul_nonneg (taylor_constant_pos p hp).le hC₂
  have hD : 0 ≤ D := Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have hAD : 0 ≤ A * D := mul_nonneg hA hD
  have hR : 0 < R := by dsimp [R]; nlinarith
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hB : 0 ≤ B := integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hμ : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
  have he := terminal_energy_bound hp hf hLp b hb hb0 hbudget C₂ Cₛ hC₂ hCₛ hsecond hhigh N
  have hz : (∫ ω, |f 0 ω| ^ p ∂μ) = 0 := by
    simp only [hzero, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), integral_zero]
  rw [hz, zero_add] at he
  have hq := (maximal_lower_power_bound hp hf N (hLp N) R hR).2
  have hd := real_doob_moment (by linarith : 1 < p) hf N (hLp N)
  have hq' : Q ≤ R ^ (p - 2) * μ.real Set.univ + D * B / R ^ 2 :=
    hq.trans (add_le_add_left (div_le_div_of_nonneg_right hd hR2.le) _)
  have hcoef : A * D / R ^ 2 ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hR2).mpr
    dsimp [R]
    nlinarith [sq_nonneg (2 * A * D)]
  have he' : B ≤ (A * R ^ (p - 2) + taylorConstant p * Cₛ) * μ.real Set.univ + (A * D / R ^ 2) * B := by
    calc
      B ≤ A * Q + taylorConstant p * Cₛ * μ.real Set.univ := by
        dsimp [A, B, Q]; nlinarith only [he]
      _ ≤ A * (R ^ (p - 2) * μ.real Set.univ + D * B / R ^ 2) + taylorConstant p * Cₛ * μ.real Set.univ :=
        add_le_add_right (mul_le_mul_of_nonneg_left hq' hA) _
      _ = _ := by ring
  have hhalf := mul_le_mul_of_nonneg_right hcoef hB
  change B ≤ (1 + 2 * (A * R ^ (p - 2) + taylorConstant p * Cₛ)) * μ.real Set.univ
  nlinarith [he', hhalf]

theorem positive_conditional_ofReal [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (Y : Ω → ℝ) (hY : @Measurable Ω ℝ mΩ inferInstance Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hYi : Integrable Y μ) :
    positiveConditionalMoment (mΩ := mΩ) m μ (fun ω => ENNReal.ofReal (Y ω)) =ᵐ[μ]
      fun ω => ENNReal.ofReal ((μ[Y | m]) ω) := by
  letI : MeasurableSpace Ω := mΩ
  apply positive_moment_unique m μ hm _ _ hY.ennreal_ofReal
    stronglyMeasurable_condExp.measurable.ennreal_ofReal
  intro S hS
  have hCE0 := condExp_nonneg (m := m) (ae_of_all μ hY0)
  calc
    (∫⁻ ω in S, ENNReal.ofReal ((μ[Y | m]) ω) ∂μ) = ENNReal.ofReal (∫ ω in S, (μ[Y | m]) ω ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal integrable_condExp.restrict (ae_restrict_of_ae hCE0)).symm
    _ = ENNReal.ofReal (∫ ω in S, Y ω ∂μ) := congrArg ENNReal.ofReal (setIntegral_condExp hm hYi hS)
    _ = ∫⁻ ω in S, ENNReal.ofReal (Y ω) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hYi.restrict (ae_restrict_of_ae (ae_of_all μ hY0))

theorem positive_moment_integrable_bound [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (Y : Ω → ℝ) (hY : @Measurable Ω ℝ mΩ inferInstance Y) (hY0 : ∀ ω, 0 ≤ Y ω) (K : ℝ)
    (hbound : positiveConditionalMoment (mΩ := mΩ) m μ (fun ω => ENNReal.ofReal (Y ω)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal K) : Integrable Y μ := by
  letI : MeasurableSpace Ω := mΩ
  have he := positive_moment_set_integral m μ hm (fun ω => ENNReal.ofReal (Y ω))
    hY.ennreal_ofReal Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at he
  refine ⟨hY.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all μ hY0)).mpr ?_⟩
  rw [← he]
  exact (lintegral_mono_ae hbound).trans_lt (by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ))

theorem positive_moment_real_bound [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (Y B : Ω → ℝ) (hY : @Measurable Ω ℝ mΩ inferInstance Y) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hYi : Integrable Y μ) (hB0 : ∀ ω, 0 ≤ B ω)
    (hbound : positiveConditionalMoment (mΩ := mΩ) m μ (fun ω => ENNReal.ofReal (Y ω)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (B ω)) : μ[Y | m] ≤ᵐ[μ] B := by
  letI : MeasurableSpace Ω := mΩ
  filter_upwards [positive_conditional_ofReal m hm Y hY hY0 hYi, hbound] with ω he hb
  rw [he] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (hB0 ω)).mp hb

theorem increment_memLp_of_positive_budget [IsFiniteMeasure μ] {F : Filtration ℕ mΩ}
    {f : ℕ → Ω → ℝ} {p : ℝ} (hp : 2 < p) (hf : Martingale f F μ)
    (b : ℕ → Ω → ℝ) (hb0 : ∀ n ω, 0 ≤ b n ω) (hb1 : ∀ n ω, b n ω ≤ 1)
    (Cₛ : ℝ) (hCₛ : 0 ≤ Cₛ)
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (|increment f n ω| ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (Cₛ * b n ω ^ (p / 2))) (n : ℕ) :
    MemLp (increment f n) (ENNReal.ofReal p) μ := by
  have hmeas : Measurable (increment f n) :=
    ((hf.stronglyMeasurable (n + 1)).measurable.mono (F.le (n + 1)) le_rfl).sub
      ((hf.stronglyMeasurable n).measurable.mono (F.le n) le_rfl)
  have hY : Measurable (fun ω => |increment f n ω| ^ p) :=
    (continuous_abs.measurable.comp hmeas).pow_const p
  have hi := positive_moment_integrable_bound (F n) (F.le n) _ hY
    (fun ω => Real.rpow_nonneg (abs_nonneg _) _) Cₛ (by
      filter_upwards [hhigh n] with ω hω
      exact hω.trans (ENNReal.ofReal_le_ofReal (by
        have h := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one (hb0 n ω) (hb1 n ω) (by linarith : 0 ≤ p / 2)) hCₛ
        simpa only [mul_one] using h)))
  apply (integrable_norm_rpow_iff hmeas.aestronglyMeasurable
    (by simp [show 0 < p by linarith]) ENNReal.ofReal_ne_top).mp
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (show 0 ≤ p by linarith)] using hi

theorem unit_budget_moment [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 2 < p) (hf : Martingale f F μ) (hzero : ∀ ω, f 0 ω = 0)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Measurable (b n)) (hb0 : ∀ n ω, 0 ≤ b n ω)
    (hbudget : ∀ N ω, ∑ n ∈ Finset.range N, b n ω ≤ 1)
    (C₂ Cₛ : ℝ) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hsecond : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (increment f n ω ^ 2)) ≤ᵐ[μ] fun ω => ENNReal.ofReal (C₂ * b n ω))
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|increment f n ω| ^ p)) ≤ᵐ[μ] fun ω => ENNReal.ofReal (Cₛ * b n ω ^ (p / 2)))
    (N : ℕ) : (∫ ω, |f N ω| ^ p ∂μ) ≤ terminalConstant p C₂ Cₛ * μ.real Set.univ := by
  have hb1 (n : ℕ) (ω : Ω) : b n ω ≤ 1 :=
    (Finset.single_le_sum (fun j (_ : j ∈ Finset.range (n + 1)) => hb0 j ω)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (hbudget (n + 1) ω)
  have hΔLp := increment_memLp_of_positive_budget hp hf b hb0 hb1 Cₛ hCₛ hhigh
  have hLp (n : ℕ) : MemLp (f n) (ENNReal.ofReal p) μ := by
    induction n with
    | zero => simpa only [show f 0 = fun _ => 0 from funext hzero] using (MemLp.zero : MemLp (0 : Ω → ℝ) (ENNReal.ofReal p) μ)
    | succ n ih =>
      apply MemLp.ae_eq _ (ih.add (hΔLp n))
      filter_upwards with ω
      dsimp [increment]
      ring
  have hmeas (n : ℕ) : Measurable (increment f n) :=
    ((hf.stronglyMeasurable (n + 1)).measurable.mono (F.le (n + 1)) le_rfl).sub
      ((hf.stronglyMeasurable n).measurable.mono (F.le n) le_rfl)
  apply unit_budget_terminal_moment hp hf hLp hzero b hb hb0 hbudget C₂ Cₛ hC₂ hCₛ _ _ N
  · intro n
    have hi : Integrable (fun ω => increment f n ω ^ 2) μ := by
      apply MemLp.integrable_sq
      apply (hΔLp n).mono_exponent
      simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ p by linarith)
    exact positive_moment_real_bound (F n) (F.le n) _ _ ((hmeas n).pow_const 2)
      (fun ω => sq_nonneg _) hi (fun ω => mul_nonneg hC₂ (hb0 n ω)) (hsecond n)
  · intro n
    exact positive_moment_real_bound (F n) (F.le n) _ _
      ((continuous_abs.measurable.comp (hmeas n)).pow_const p)
      (fun ω => Real.rpow_nonneg (abs_nonneg _) _)
      (absolute_power_integrable (by linarith : 0 < p) (hΔLp n))
      (fun ω => mul_nonneg hCₛ (Real.rpow_nonneg (hb0 n ω) _)) (hhigh n)

theorem process_memLp_of_increments {f : ℕ → Ω → ℝ} {p : ℝ≥0∞}
    (hzero : ∀ ω, f 0 ω = 0) (hΔLp : ∀ n, MemLp (increment f n) p μ) :
    ∀ n, MemLp (f n) p μ := by
  intro n
  induction n with
  | zero => simpa only [show f 0 = fun _ => 0 from funext hzero] using (MemLp.zero : MemLp (0 : Ω → ℝ) p μ)
  | succ n ih =>
    apply MemLp.ae_eq _ (ih.add (hΔLp n))
    filter_upwards with ω
    dsimp [increment]
    ring

theorem unit_budget_maximal_moment [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 2 < p) (hf : Martingale f F μ) (hzero : ∀ ω, f 0 ω = 0)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Measurable (b n)) (hb0 : ∀ n ω, 0 ≤ b n ω)
    (hbudget : ∀ N ω, ∑ n ∈ Finset.range N, b n ω ≤ 1)
    (C₂ Cₛ : ℝ) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hsecond : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (increment f n ω ^ 2)) ≤ᵐ[μ] fun ω => ENNReal.ofReal (C₂ * b n ω))
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|increment f n ω| ^ p)) ≤ᵐ[μ] fun ω => ENNReal.ofReal (Cₛ * b n ω ^ (p / 2)))
    (N : ℕ) : (∫ ω, (Doob.runMax (fun n ω => |f n ω|) N ω) ^ p ∂μ) ≤ ((p / (p - 1)) ^ p * terminalConstant p C₂ Cₛ) * μ.real Set.univ := by
  have hb1 (n : ℕ) (ω : Ω) : b n ω ≤ 1 :=
    (Finset.single_le_sum (fun j (_ : j ∈ Finset.range (n + 1)) => hb0 j ω)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (hbudget (n + 1) ω)
  have hΔLp := increment_memLp_of_positive_budget hp hf b hb0 hb1 Cₛ hCₛ hhigh
  have hLp := process_memLp_of_increments hzero hΔLp
  have hd := real_doob_moment (by linarith : 1 < p) hf N (hLp N)
  have ht := unit_budget_moment hp hf hzero b hb hb0 hbudget C₂ Cₛ hC₂ hCₛ hsecond hhigh N
  have hD : 0 ≤ (p / (p - 1)) ^ p := Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  exact hd.trans ((mul_le_mul_of_nonneg_left ht hD).trans_eq (mul_assoc _ _ _).symm)

noncomputable def maximalConstant (p C₂ Cₛ : ℝ) : ℝ := (p / (p - 1)) ^ p * terminalConstant p C₂ Cₛ

theorem maximal_constant_pos {p C₂ Cₛ : ℝ} (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ) :
    0 < maximalConstant p C₂ Cₛ := by
  have ht := (taylor_constant_pos p hp).le
  have hD : 0 < (p / (p - 1)) ^ p := Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _
  dsimp [maximalConstant]
  apply mul_pos hD
  dsimp [terminalConstant]
  positivity

theorem unit_budget_infinite_moment [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 2 < p) (hf : Martingale f F μ) (hzero : ∀ ω, f 0 ω = 0)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Measurable (b n)) (hb0 : ∀ n ω, 0 ≤ b n ω)
    (hbudget : ∀ N ω, ∑ n ∈ Finset.range N, b n ω ≤ 1)
    (C₂ Cₛ : ℝ) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hsecond : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (increment f n ω ^ 2)) ≤ᵐ[μ] fun ω => ENNReal.ofReal (C₂ * b n ω))
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|increment f n ω| ^ p)) ≤ᵐ[μ] fun ω => ENNReal.ofReal (Cₛ * b n ω ^ (p / 2)))
    : (∫⁻ ω, ⨆ n : ℕ, ENNReal.ofReal (|f n ω| ^ p) ∂μ) ≤
      ENNReal.ofReal (maximalConstant p C₂ Cₛ) * μ Set.univ := by
  let V : ℕ → Ω → ℝ := fun N => Doob.runMax (fun n ω => |f n ω|) N
  have h0 (N : ℕ) (ω : Ω) : 0 ≤ V N ω := Doob.runMax_nonneg (fun n ω => abs_nonneg (f n ω)) N ω
  have hmeas (N : ℕ) : Measurable (fun ω => ENNReal.ofReal (V N ω ^ p)) :=
    ((Doob.runMax_measurable (Doob.absolute_martingale_submartingale hf) N).pow_const p).ennreal_ofReal
  have hmono : Monotone (fun N ω => ENNReal.ofReal (V N ω ^ p)) := by
    intro i j hij ω
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow (h0 i ω) _ (by linarith)
    apply (Finset.sup'_le_iff _ _).mpr
    intro k hk
    exact Finset.le_sup' (fun k => |f k ω|) (Finset.mem_range.mpr
      (Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hij)))
  have hb1 (n : ℕ) (ω : Ω) : b n ω ≤ 1 :=
    (Finset.single_le_sum (fun j (_ : j ∈ Finset.range (n + 1)) => hb0 j ω)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (hbudget (n + 1) ω)
  have hLp := process_memLp_of_increments hzero
    (increment_memLp_of_positive_budget hp hf b hb0 hb1 Cₛ hCₛ hhigh)
  calc
    _ ≤ ∫⁻ ω, ⨆ N : ℕ, ENNReal.ofReal (V N ω ^ p) ∂μ := by
      apply lintegral_mono
      intro ω
      apply iSup_le
      intro n
      apply le_iSup_of_le n
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow (abs_nonneg _) _ (by linarith)
      exact Finset.le_sup' (fun k => |f k ω|) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    _ = ⨆ N : ℕ, ∫⁻ ω, ENNReal.ofReal (V N ω ^ p) ∂μ := lintegral_iSup hmeas hmono
    _ ≤ ENNReal.ofReal (maximalConstant p C₂ Cₛ) * μ Set.univ := by
      apply iSup_le
      intro N
      have he := ofReal_integral_eq_lintegral_ofReal
        (maximal_power_integrable (by linarith : 1 < p) hf N (hLp N))
        (ae_of_all μ fun ω => Real.rpow_nonneg (h0 N ω) _)
      rw [← he]
      have h := ENNReal.ofReal_le_ofReal
        (unit_budget_maximal_moment hp hf hzero b hb hb0 hbudget C₂ Cₛ hC₂ hCₛ hsecond hhigh N)
      change _ ≤ ENNReal.ofReal (maximalConstant p C₂ Cₛ * μ.real Set.univ) at h
      rw [ENNReal.ofReal_mul (maximal_constant_pos hp hC₂ hCₛ).le,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] at h
      exact h

end Paper002.Moment
