import Paper.ReferenceFiltration
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.NoiseSquare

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


theorem nonnegative_power_holder (q x y : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ q - y ^ q| ≤ |x - y| ^ q := by
  rcases le_total x y with hxy | hyx
  · have h := Real.rpow_add_le_add_rpow hx (sub_nonneg.mpr hxy) hq.le hq1
    have he : x + (y - x) = y := by ring
    rw [he] at h
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hx hxy hq.le)), abs_of_nonpos (sub_nonpos.mpr hxy)]
    simpa only [neg_sub] using (show y ^ q - x ^ q ≤ (y - x) ^ q by linarith)
  · have h := Real.rpow_add_le_add_rpow hy (sub_nonneg.mpr hyx) hq.le hq1
    have he : y + (x - y) = x := by ring
    rw [he] at h
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy hyx hq.le)), abs_of_nonneg (sub_nonneg.mpr hyx)]
    linarith

noncomputable def signedPower (q x : ℝ) : ℝ := |x| ^ (q - 1) * x

theorem signed_power_nonneg (q x : ℝ) (hq : 0 < q) (hx : 0 ≤ x) : signedPower q x = x ^ q := by
  dsimp [signedPower]
  rw [abs_of_nonneg hx, ← Real.rpow_add_one' hx (by linarith : q - 1 + 1 ≠ 0)]
  congr 1; ring

theorem signed_power_nonpos (q x : ℝ) (hq : 0 < q) (hx : x ≤ 0) : signedPower q x = -((-x) ^ q) := by
  have h := signed_power_nonneg q (-x) hq (by linarith)
  dsimp [signedPower] at h ⊢
  rw [abs_neg] at h
  nlinarith only [h]

theorem opposite_power_bound (q a b : ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ q + b ^ q ≤ 2 * (a + b) ^ q := by
  have h1 := Real.rpow_le_rpow ha (le_add_of_nonneg_right hb) hq
  have h2 := Real.rpow_le_rpow hb (le_add_of_nonneg_left ha) hq
  linarith

theorem signed_power_holder (q x y : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    |signedPower q x - signedPower q y| ≤ 2 * |x - y| ^ q := by
  have hd : |x - y| ^ q ≤ 2 * |x - y| ^ q := by nlinarith [Real.rpow_nonneg (abs_nonneg (x - y)) q]
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · rw [signed_power_nonneg q x hq hx, signed_power_nonneg q y hq hy]
      exact (nonnegative_power_holder q x y hq hq1 hx hy).trans hd
    · have hy0 : y ≤ 0 := by linarith
      rw [signed_power_nonneg q x hq hx, signed_power_nonpos q y hq hy0, sub_neg_eq_add,
        abs_of_nonneg (add_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg (neg_nonneg.mpr hy0) _)),
        abs_of_nonneg (by linarith : 0 ≤ x - y)]
      simpa only [sub_eq_add_neg] using opposite_power_bound q x (-y) hq.le hx (by linarith)
  · have hx0 : x ≤ 0 := by linarith
    by_cases hy : 0 ≤ y
    · rw [signed_power_nonpos q x hq hx0, signed_power_nonneg q y hq hy]
      have he : -((-x) ^ q) - y ^ q = -((-x) ^ q + y ^ q) := by ring
      rw [he, abs_neg, abs_of_nonneg (add_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ -x) _) (Real.rpow_nonneg hy _))]
      have hab : |x - y| = -x + y := by rw [abs_of_nonpos (by linarith)]; ring
      rw [hab]
      exact opposite_power_bound q (-x) y hq.le (by linarith) hy
    · have hy0 : y ≤ 0 := by linarith
      have h := nonnegative_power_holder q (-x) (-y) hq hq1 (by linarith) (by linarith)
      rw [signed_power_nonpos q x hq hx0, signed_power_nonpos q y hq hy0]
      have hh : |-((-x) ^ q) - -((-y) ^ q)| ≤ |x - y| ^ q := by
        simpa only [neg_sub_neg, abs_sub_comm] using h
      exact hh.trans hd

theorem small_power_taylor (p x y : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) :
    |x + y| ^ p ≤ |x| ^ p + p * |x| ^ (p - 2) * x * y + 2 * p * |y| ^ p := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < p - 1 := by linarith
  have hq1 : p - 1 ≤ 1 := by linarith
  have hex : p - 1 - 1 = p - 2 := by ring
  let g0 := p * |x| ^ (p - 2) * x * y
  let D : ℝ → ℝ := fun t => p * (signedPower (p - 1) (x + t * y) - signedPower (p - 1) x) * y
  have ha (t : ℝ) : HasDerivAt (fun t : ℝ => x + t * y) y t := by
    simpa using ((hasDerivAt_id t).mul_const y).const_add x
  have hF (t : ℝ) : HasDerivAt (fun t : ℝ => |x + t * y| ^ p - g0 * t) (D t) t := by
    have h := ((hasDerivAt_abs_rpow (x + t * y) hp).comp t (ha t)).sub ((hasDerivAt_id t).const_mul g0)
    convert h using 1
    dsimp [D, signedPower, g0]
    rw [hex]
    ring
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖D t‖ ≤ 2 * p * |y| ^ p := by
    have hG := signed_power_holder (p - 1) (x + t * y) x hq hq1
    simp only [add_sub_cancel_left] at hG
    have hty : |t * y| ≤ |y| := by
      rw [abs_mul]
      have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1 (abs_nonneg y)
    dsimp [D]
    rw [abs_mul, abs_mul, abs_of_pos hp0]
    calc
      _ ≤ p * (2 * |t * y| ^ (p - 1)) * |y| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hp0.le) (abs_nonneg y)
      _ ≤ p * (2 * |y| ^ (p - 1)) * |y| := by gcongr
      _ = _ := by
        rw [show p * (2 * |y| ^ (p - 1)) * |y| = 2 * p * (|y| ^ (p - 1) * |y|) by ring,
          ← Real.rpow_add_one' (abs_nonneg y) (by linarith : p - 1 + 1 ≠ 0)]
        congr 1
        ring
  have hr := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t (_ : t ∈ Icc (0 : ℝ) 1) => (hF t).hasDerivWithinAt) hbound
  have hl := le_abs_self ((|x + 1 * y| ^ p - g0 * 1) - (|x + 0 * y| ^ p - g0 * 0))
  rw [Real.norm_eq_abs] at hr
  dsimp [g0] at hr hl
  simp only [one_mul, zero_mul, add_zero, mul_one, mul_zero, sub_zero] at hr hl
  linarith


theorem first_order_cross_integrable {p : ℝ} (hp : 1 < p) {U X : Ω → ℝ}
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

theorem small_martingale_power_step [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (U X : Ω → ℝ) (hUm : Measurable[m] U)
    (hU : MemLp U (ENNReal.ofReal p) μ) (hX : MemLp X (ENNReal.ofReal p) μ)
    (hmean : μ[X | m] =ᵐ[μ] fun _ => 0) :
    (∫ ω, |U ω + X ω| ^ p ∂μ) ≤ (∫ ω, |U ω| ^ p ∂μ) + 2 * p * (∫ ω, |X ω| ^ p ∂μ) := by
  letI : MeasurableSpace Ω := mΩ
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hUi := absolute_power_integrable (μ := μ) (by linarith : 0 < p) hU
  have hXi := absolute_power_integrable (μ := μ) (by linarith : 0 < p) hX
  have hsum := absolute_power_integrable (μ := μ) (by linarith : 0 < p) (hU.add hX)
  have hcross := first_order_cross_integrable (μ := μ) hp hU hX
  have hz : (∫ ω, |U ω| ^ (p - 2) * U ω * X ω ∂μ) = 0 :=
    predictable_zero_integral m hm _ X
      ((((continuous_abs.measurable.comp hUm).pow_const (p - 2)).mul hUm).stronglyMeasurable)
      hcross (hX.integrable h1) hmean
  have hr := integral_mono_ae hsum
    ((hUi.add (hcross.const_mul p)).add (hXi.const_mul (2 * p)))
    (ae_of_all μ fun ω => by
      simpa only [Pi.add_apply, mul_assoc] using small_power_taylor p (U ω) (X ω) hp hp2)
  have he1 := integral_add (hUi.add (hcross.const_mul p)) (hXi.const_mul (2 * p))
  have he2 := integral_add hUi (hcross.const_mul p)
  dsimp only [Pi.add_apply, Pi.mul_apply] at he1 he2 hr
  rw [he1, he2, integral_const_mul, hz, mul_zero, add_zero, integral_const_mul] at hr
  exact hr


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



theorem weighted_prefix_identity (D : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, D j) =
      (N : ℝ) * (∑ j ∈ Finset.range N, D j / (j + 1)) -
        ∑ k ∈ Finset.range N, (∑ j ∈ Finset.range k, D j / (j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [ih, Nat.cast_add, Nat.cast_one]
    have hn : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    <;> ring

theorem mean_zero_of_weighted_prefix_converges (D : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fun N => ∑ j ∈ Finset.range N, D j / (j + 1)) atTop (𝓝 c)) :
    Tendsto (fun N => (∑ j ∈ Finset.range N, D j) / N) atTop (𝓝 0) := by
  have hh := h.sub h.cesaro
  simp only [sub_self] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  conv_rhs => rw [weighted_prefix_identity]
  field_simp
  <;> ring

variable [IsProbabilityMeasure μ]

theorem scalar_terminal_bound {F : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hD : ∀ n, Measurable[F (n + 1)] (D n))
    (hLp : ∀ n, MemLp (D n) (ENNReal.ofReal p) μ)
    (hmean : ∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0) (N : ℕ) :
    (∫ ω, |differenceSum D N ω| ^ p ∂μ) ≤
      2 * p * ∑ j ∈ Finset.range N, ∫ ω, |D j ω| ^ p ∂μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hI (n : ℕ) := (hLp n).integrable hp1
  induction N with
  | zero => simp [differenceSum, Real.zero_rpow (by linarith : p ≠ 0)]
  | succ N ih =>
    have hU : MemLp (differenceSum D N) (ENNReal.ofReal p) μ := by
      simpa only [differenceSum, Finset.sum_apply] using memLp_finset_sum (Finset.range N) (fun j _ => hLp j)
    have had := (difference_martingale F D (fun n => (hD n).stronglyMeasurable) hI hmean).stronglyMeasurable N
    have hs := small_martingale_power_step (F N) (F.le N) hp hp2
      (differenceSum D N) (D N) had.measurable hU (hLp N) (hmean N)
    have he (ω : Ω) : differenceSum D N ω + D N ω = differenceSum D (N + 1) ω := by
      simp [differenceSum, Finset.sum_range_succ]
    simp_rw [he] at hs
    rw [Finset.sum_range_succ]
    nlinarith only [hs, ih]

theorem martingale_series_converges {F : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hD : ∀ n, Measurable[F (n + 1)] (D n))
    (hLp : ∀ n, MemLp (D n) (ENNReal.ofReal p) μ)
    (hmean : ∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0)
    (hsum : Summable (fun n => ∫ ω, |D n ω| ^ p ∂μ)) :
    ∀ᵐ ω ∂μ, ∃ c : ℝ, Tendsto (fun N => differenceSum D N ω) atTop (𝓝 c) := by
  let C := 1 + 2 * p * ∑' n, ∫ ω, |D n ω| ^ p ∂μ
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hI (n : ℕ) := (hLp n).integrable hp1
  apply (difference_martingale F D (fun n => (hD n).stronglyMeasurable) hI hmean).submartingale.exists_ae_tendsto_of_bdd (R := C.toNNReal)
  intro N
  have hU : MemLp (differenceSum D N) (ENNReal.ofReal p) μ := by
    simpa only [differenceSum, Finset.sum_apply] using memLp_finset_sum (Finset.range N) (fun j _ => hLp j)
  have hpower := absolute_power_integrable (by linarith : 0 < p) hU
  have hUI := hU.integrable hp1
  have hpoint (x : ℝ) : |x| ≤ 1 + |x| ^ p := by
    by_cases hx : |x| ≤ 1
    · exact hx.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · have hh := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ |x|) hp.le
      simpa only [Real.rpow_one] using hh.trans (le_add_of_nonneg_left zero_le_one)
  have hint := integral_mono_ae hUI.norm ((integrable_const (1 : ℝ)).add hpower)
    (ae_of_all μ fun ω => by simpa only [Real.norm_eq_abs] using hpoint (differenceSum D N ω))
  have hterm := scalar_terminal_bound hp hp2 hD hLp hmean N
  have hpartial := hsum.sum_le_tsum (Finset.range N)
    (fun n _ => integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) p)
  have hbound : (∫ ω, ‖differenceSum D N ω‖ ∂μ) ≤ C := by
    change (∫ ω, ‖differenceSum D N ω‖ ∂μ) ≤ (∫ ω, 1 + |differenceSum D N ω| ^ p ∂μ) at hint
    rw [integral_add (integrable_const (1 : ℝ)) hpower] at hint
    simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul] at hint
    simp only [Real.norm_eq_abs] at hint
    dsimp [C]
    nlinarith [mul_nonneg (show 0 ≤ 2 * p by linarith) (sub_nonneg.mpr hpartial)]
  rw [eLpNorm_one_eq_lintegral_enorm]
  have he := ofReal_integral_norm_eq_lintegral_enorm hUI
  rw [← he]
  exact ENNReal.ofReal_le_ofReal hbound

theorem martingale_mean_zero_of_summable_scaled_moments
    {F : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} {p : ℝ}
    (hp : 1 < p) (hp2 : p ≤ 2)
    (hD : ∀ n, Measurable[F (n + 1)] (D n))
    (hLp : ∀ n, MemLp (D n) (ENNReal.ofReal p) μ)
    (hmean : ∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0)
    (hsum : Summable (fun n => (∫ ω, |D n ω| ^ p ∂μ) / ((n : ℝ) + 1) ^ p)) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => (∑ j ∈ Finset.range N, D j ω) / N) atTop (𝓝 0) := by
  let X : ℕ → Ω → ℝ := fun n ω => D n ω / ((n : ℝ) + 1)
  have hm (n : ℕ) : μ[X n | F n] =ᵐ[μ] fun _ => 0 := by
    filter_upwards [condExp_smul (((n : ℝ) + 1)⁻¹) (D n) (F n), hmean n] with ω he hz
    have heq : X n = (((n : ℝ) + 1)⁻¹) • D n := by funext ω; dsimp [X]; simp [div_eq_mul_inv, mul_comm]
    rw [heq]
    simpa only [Pi.smul_apply, smul_eq_mul, hz, mul_zero] using he
  have hXLp (n : ℕ) : MemLp (X n) (ENNReal.ofReal p) μ := by
    have heq : X n = (((n : ℝ) + 1)⁻¹) • D n := by
      funext ω; simp [X, div_eq_mul_inv, mul_comm]
    rw [heq]
    exact (hLp n).const_smul _
  have hXi (n : ℕ) : (∫ ω, |X n ω| ^ p ∂μ) =
      (∫ ω, |D n ω| ^ p ∂μ) / ((n : ℝ) + 1) ^ p := by
    change (∫ ω, |D n ω / ((n : ℝ) + 1)| ^ p ∂μ) = _
    simp_rw [abs_div, Real.div_rpow (abs_nonneg _) (abs_nonneg _)]
    simp_rw [abs_of_pos (show 0 < (n : ℝ) + 1 by positivity)]
    exact integral_div _ _
  have hs : Summable (fun n => ∫ ω, |X n ω| ^ p ∂μ) := by
    simpa only [hXi] using hsum
  have hx := martingale_series_converges hp hp2
    (fun n => (hD n).div_const _) hXLp hm hs
  filter_upwards [hx] with ω hω
  obtain ⟨c,hc⟩ := hω
  exact mean_zero_of_weighted_prefix_converges (fun n => D n ω) c hc


theorem martingale_mean_zero_of_uniform_moment
    {F : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} {p : ℝ}
    (hp : 1 < p) (hp2 : p ≤ 2)
    (hD : ∀ n, Measurable[F (n + 1)] (D n))
    (hLp : ∀ n, MemLp (D n) (ENNReal.ofReal p) μ)
    (hmean : ∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0)
    (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ n, (∫ ω, |D n ω| ^ p ∂μ) ≤ K) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => (∑ j ∈ Finset.range N, D j ω) / N) atTop (𝓝 0) := by
  apply martingale_mean_zero_of_summable_scaled_moments hp hp2 hD hLp hmean
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ p) := by
    convert (Real.summable_one_div_nat_add_rpow (1 : ℝ) p).mpr hp using 1
    ext n
    rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  apply (hs.mul_left K).of_nonneg_of_le
  · intro n
    exact div_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
  · intro n
    simpa only [mul_one_div] using div_le_div_of_nonneg_right (hbound n) (by positivity : 0 ≤ ((n : ℝ) + 1) ^ p)

noncomputable def momentKeep (c : ℕ → Ω → ℝ≥0∞) (K : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ j, j ≤ n → c j ω ≤ ENNReal.ofReal K}

theorem moment_keep_measurable (F : Filtration ℕ mΩ) (c : ℕ → Ω → ℝ≥0∞)
    (hc : ∀ n, Measurable[F n] (c n)) (K : ℝ) (n : ℕ) :
    MeasurableSet[F n] (momentKeep c K n) := by
  simp only [momentKeep, Set.setOf_forall]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro hj
  exact measurableSet_le ((hc j).mono (F.mono hj) le_rfl) measurable_const

theorem martingale_mean_zero_of_local_conditional_moments
    {F : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} {p : ℝ}
    (hp : 1 < p) (hp2 : p ≤ 2)
    (hD : ∀ n, Measurable[F (n + 1)] (D n))
    (hI : ∀ n, Integrable (D n) μ)
    (hmean : ∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0)
    (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ n, Measurable[F n] (c n))
    (hconditional : ∀ n S, MeasurableSet[F n] S →
      (∫⁻ ω in S, ENNReal.ofReal (|D n ω| ^ p) ∂μ) ≤ ∫⁻ ω in S, c n ω ∂μ)
    (hbounded : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n, c n ω ≤ ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => (∑ j ∈ Finset.range N, D j ω) / N) atTop (𝓝 0) := by
  classical
  let X : ℕ → ℕ → Ω → ℝ := fun k n => (momentKeep c (k : ℝ) n).indicator (D n)
  have hlocal (k : ℕ) : ∀ᵐ ω ∂μ,
      Tendsto (fun N => (∑ j ∈ Finset.range N, X k j ω) / N) atTop (𝓝 0) := by
    have hS (n : ℕ) : MeasurableSet[F n] (momentKeep c (k : ℝ) n) :=
      moment_keep_measurable F c hc _ n
    have hXA (n : ℕ) : Measurable[F (n + 1)] (X k n) :=
      (hD n).indicator (F.mono (Nat.le_succ n) _ (hS n))
    have hXP (n : ℕ) : (fun ω => |X k n ω| ^ p) =
        (momentKeep c (k : ℝ) n).indicator (fun ω => |D n ω| ^ p) := by
      funext ω
      by_cases hω : ω ∈ momentKeep c (k : ℝ) n
      · simp [X, hω]
      · simp [X, hω, Real.zero_rpow (by linarith : p ≠ 0)]
    have hlin (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (|X k n ω| ^ p) ∂μ) ≤ ENNReal.ofReal (k : ℝ) := by
      simp_rw [congrFun (hXP n)]
      have he : (fun ω => ENNReal.ofReal ((momentKeep c (k : ℝ) n).indicator (fun ω => |D n ω| ^ p) ω)) =
          (momentKeep c (k : ℝ) n).indicator (fun ω => ENNReal.ofReal (|D n ω| ^ p)) := by
        funext ω
        by_cases hω : ω ∈ momentKeep c (k : ℝ) n <;> simp [hω]
      rw [he, lintegral_indicator (F.le n _ (hS n))]
      calc
        _ ≤ ∫⁻ ω in momentKeep c (k : ℝ) n, c n ω ∂μ := hconditional n _ (hS n)
        _ ≤ ∫⁻ ω in momentKeep c (k : ℝ) n, ENNReal.ofReal (k : ℝ) ∂μ := by
          apply setLIntegral_mono' (F.le n _ (hS n))
          intro ω hω
          exact hω n le_rfl
        _ ≤ ENNReal.ofReal (k : ℝ) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
          have hμ : μ (momentKeep c (k : ℝ) n) ≤ 1 := prob_le_one
          exact (mul_le_mul_left' hμ _).trans_eq (mul_one _)
    have hL (n : ℕ) : MemLp (X k n) (ENNReal.ofReal p) μ := by
      apply (integrable_norm_rpow_iff ((hXA n).mono (F.le (n+1)) le_rfl).aestronglyMeasurable
        (by simp [show 0 < p by linarith]) ENNReal.ofReal_ne_top).mp
      simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal (show 0 ≤ p by linarith)]
      refine ⟨(((hXA n).mono (F.le (n+1)) le_rfl).norm.pow_const p).aestronglyMeasurable, ?_⟩
      exact (hasFiniteIntegral_iff_ofReal (ae_of_all μ fun ω => Real.rpow_nonneg (abs_nonneg _) _)).mpr
        ((hlin n).trans_lt ENNReal.ofReal_lt_top)
    have hm (n : ℕ) : μ[X k n | F n] =ᵐ[μ] fun _ => 0 := by
      filter_upwards [condExp_indicator (hI n) (hS n), hmean n] with ω he hz
      change (μ[(momentKeep c (k : ℝ) n).indicator (D n) | F n]) ω = 0
      rw [he]
      by_cases hω : ω ∈ momentKeep c (k : ℝ) n <;> simp [hω, hz]
    apply martingale_mean_zero_of_uniform_moment hp hp2 hXA hL hm (k : ℝ) (Nat.cast_nonneg _)
    intro n
    have hi := absolute_power_integrable (by linarith : 0 < p) (hL n)
    have he := ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all μ fun ω => Real.rpow_nonneg (abs_nonneg _) p)
    have hb := (hlin n)
    rw [← he] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg k)).mp hb
  have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ,
      Tendsto (fun N => (∑ j ∈ Finset.range N, X k j ω) / N) atTop (𝓝 0) := ae_all_iff.mpr hlocal
  filter_upwards [hbounded, hall] with ω hb hl
  obtain ⟨K,hK,hcK⟩ := hb
  obtain ⟨k,hk⟩ := exists_nat_ge K
  have he (n : ℕ) : X k n ω = D n ω := by
    apply Set.indicator_of_mem
    intro j hj
    exact (hcK j).trans (ENNReal.ofReal_le_ofReal hk)
  simpa only [he] using hl k

end GramCov.NoiseSquare

namespace GramCov.NoiseSquare

open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

-- latex/main.tex:156-180: actual centered square increment and its moment bound.
theorem lower_power_bound (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hab : a ≤ b) :
    x ^ a ≤ 1 + x ^ b := by
  by_cases hx1 : x ≤ 1
  · have h := Real.rpow_le_rpow hx hx1 ha
    simpa using h.trans (le_add_of_nonneg_right (Real.rpow_nonneg hx b))
  · have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hab
    exact h.trans (le_add_of_nonneg_left zero_le_one)

theorem absolute_sub_power_bound (x y r : ℝ) (hr : 0 ≤ r) :
    |x - y| ^ r ≤ 2 ^ r * (|x| ^ r + |y| ^ r) := by
  have hab : |x-y| ≤ |x|+|y| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le x y
  rcases le_total |x| |y| with hxy | hyx
  · calc
      _ ≤ (2*|y|)^r := Real.rpow_le_rpow (abs_nonneg _) (by linarith) hr
      _ = 2^r * |y|^r := Real.mul_rpow (by norm_num) (abs_nonneg y)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg x) r)) (by positivity)
  · calc
      _ ≤ (2*|x|)^r := Real.rpow_le_rpow (abs_nonneg _) (by linarith) hr
      _ = 2^r * |x|^r := Real.mul_rpow (by norm_num) (abs_nonneg x)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg y) r)) (by positivity)

noncomputable def centeredMomentConstant (v r : ℝ) : ℝ := 2^r*(1+|v|^r)

theorem centered_square_moment_bound (w v ν r : ℝ) (hr : 0 ≤ r) (hνr : 2*r ≤ ν) :
    |w^2-v|^r ≤ centeredMomentConstant v r * (1+|w|^ν) := by
  have h := absolute_sub_power_bound (w^2) v r hr
  have he : |w^2|^r = |w|^(2*r) := by
    rw [abs_pow]
    simpa only [Nat.cast_ofNat] using (Real.rpow_natCast_mul (abs_nonneg w) 2 r).symm
  rw [he] at h
  have hl := lower_power_bound |w| (2*r) ν (abs_nonneg w) (by linarith) hνr
  have hc : 0 ≤ (2:ℝ)^r := by positivity
  have hm := mul_le_mul_of_nonneg_left (add_le_add_right hl (|v|^r)) hc
  have hz : 0 ≤ |v|^r*|w|^ν := mul_nonneg (by positivity) (by positivity)
  dsimp [centeredMomentConstant]
  nlinarith only [h,hm,hz,mul_nonneg hc hz]

variable [IsProbabilityMeasure μ]

theorem square_integrable_of_positive_conditional_variance
    (F : Filtration ℕ mΩ) (W : ℕ → Ω → ℝ) (v : ℝ) (hv : 0 < v)
    (hvariance : ∀ n, μ[(fun ω => W n ω^2) | F n] =ᵐ[μ] fun _ => v) :
    ∀ n, Integrable (fun ω => W n ω^2) μ := by
  intro n
  by_contra hI
  have hz := condExp_of_not_integrable (m := F n) hI
  obtain ⟨ω,hω⟩ := (hvariance n).exists
  rw [hz] at hω
  simp only [Pi.zero_apply] at hω
  linarith

theorem centered_square_conditional_mean
    (F : Filtration ℕ mΩ) (W : ℕ → Ω → ℝ) (v : ℝ)
    (hI : ∀ n, Integrable (fun ω => W n ω^2) μ)
    (hvariance : ∀ n, μ[(fun ω => W n ω^2) | F n] =ᵐ[μ] fun _ => v) :
    ∀ n, μ[(fun ω => W n ω^2-v) | F n] =ᵐ[μ] fun _ => 0 := by
  intro n
  filter_upwards [condExp_sub (hI n) (integrable_const v) (F n),hvariance n] with ω he hv
  have he' : μ[(fun ω => W n ω^2-v) | F n] ω =
      μ[(fun ω => W n ω^2) | F n] ω - μ[(fun _ => v) | F n] ω := by
    simpa only [Pi.sub_apply] using he
  rw [he',hv,condExp_const (F.le n) v]
  simp only [sub_self]

noncomputable def centeredConditionalMoment (c : ℕ → Ω → ℝ≥0∞) (v r : ℝ)
    (n : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (centeredMomentConstant v r)*(1+c n ω)

theorem centered_square_nonnegative_conditional_moment
    (F : Filtration ℕ mΩ) (W : ℕ → Ω → ℝ) (v ν r : ℝ)
    (hW : ∀ n, Measurable[F (n+1)] (W n)) (hr : 0 ≤ r) (hνr : 2*r ≤ ν)
    (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ n, Measurable[F n] (c n))
    (hconditional : ∀ n S, MeasurableSet[F n] S →
      (∫⁻ ω in S, ENNReal.ofReal (|W n ω|^ν) ∂μ) ≤ ∫⁻ ω in S, c n ω ∂μ) :
    ∀ n S, MeasurableSet[F n] S →
      (∫⁻ ω in S, ENNReal.ofReal (|W n ω^2-v|^r) ∂μ) ≤
        ∫⁻ ω in S, centeredConditionalMoment c v r n ω ∂μ := by
  intro n S hS
  have hC : 0 ≤ centeredMomentConstant v r := by dsimp [centeredMomentConstant]; positivity
  have hP : Measurable (fun ω => ENNReal.ofReal (|W n ω|^ν)) :=
    ENNReal.measurable_ofReal.comp ((((hW n).mono (F.le (n+1)) le_rfl).norm).pow_const ν)
  calc
    _ ≤ ∫⁻ ω in S, ENNReal.ofReal (centeredMomentConstant v r*(1+|W n ω|^ν)) ∂μ :=
      lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (centered_square_moment_bound (W n ω) v ν r hr hνr))
    _ = ENNReal.ofReal (centeredMomentConstant v r) *
        ((∫⁻ ω in S, (1:ℝ≥0∞) ∂μ)+(∫⁻ ω in S, ENNReal.ofReal (|W n ω|^ν) ∂μ)) := by
      simp_rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (abs_nonneg _) _),ENNReal.ofReal_one]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const]
    _ ≤ ENNReal.ofReal (centeredMomentConstant v r) *
        ((∫⁻ ω in S, (1:ℝ≥0∞) ∂μ)+(∫⁻ ω in S, c n ω ∂μ)) := by
      exact mul_le_mul_left' (add_le_add_left (hconditional n S hS) _) _
    _ = ∫⁻ ω in S, centeredConditionalMoment c v r n ω ∂μ := by
      dsimp [centeredConditionalMoment]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const]

theorem centered_square_local_moment_bounded
    (c : ℕ → Ω → ℝ≥0∞) (v r : ℝ)
    (hbounded : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n, c n ω ≤ ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      centeredConditionalMoment c v r n ω ≤ ENNReal.ofReal K := by
  filter_upwards [hbounded] with ω hω
  obtain ⟨K,hK,hcK⟩ := hω
  have hC : 0 ≤ centeredMomentConstant v r := by dsimp [centeredMomentConstant]; positivity
  refine ⟨centeredMomentConstant v r*(1+K),by positivity,?_⟩
  intro n
  dsimp [centeredConditionalMoment]
  rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_add zero_le_one hK,ENNReal.ofReal_one]
  exact mul_le_mul_left' (add_le_add_left (hcK n) _) _

theorem noise_square_mean_of_local_conditional_moments
    (F : Filtration ℕ mΩ) (W : ℕ → Ω → ℝ) (v ν r : ℝ)
    (hv : 0 < v) (hr : 1 < r) (hr2 : r ≤ 2) (hνr : 2*r ≤ ν)
    (hW : ∀ n, Measurable[F (n+1)] (W n))
    (hvariance : ∀ n, μ[(fun ω => W n ω^2) | F n] =ᵐ[μ] fun _ => v)
    (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ n, Measurable[F n] (c n))
    (hconditional : ∀ n S, MeasurableSet[F n] S →
      (∫⁻ ω in S, ENNReal.ofReal (|W n ω|^ν) ∂μ) ≤ ∫⁻ ω in S, c n ω ∂μ)
    (hbounded : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n, c n ω ≤ ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => (∑ j ∈ Finset.range N, W j ω^2) / N) atTop (𝓝 v) := by
  have hI := square_integrable_of_positive_conditional_variance F W v hv hvariance
  have hmean := centered_square_conditional_mean F W v hI hvariance
  have hD : ∀ n, Measurable[F (n+1)] (fun ω => W n ω^2-v) :=
    fun n => ((hW n).pow_const 2).sub_const v
  have hDI : ∀ n, Integrable (fun ω => W n ω^2-v) μ :=
    fun n => (hI n).sub (integrable_const v)
  have hcm : ∀ n, Measurable[F n] (centeredConditionalMoment c v r n) :=
    fun n => measurable_const.mul (measurable_const.add (hc n))
  have hcond := centered_square_nonnegative_conditional_moment F W v ν r hW (by linarith) hνr c hc hconditional
  have hbound := centered_square_local_moment_bounded c v r hbounded
  have hlaw := martingale_mean_zero_of_local_conditional_moments hr hr2 hD hDI hmean
    (centeredConditionalMoment c v r) hcm hcond hbound
  filter_upwards [hlaw] with ω hω
  have hplus := hω.add_const v
  simp only [zero_add] at hplus
  apply hplus.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp
  <;> ring

theorem noise_square_strong_law
    (F : Filtration ℕ mΩ) (W : ℕ → Ω → ℝ) (v ν : ℝ)
    (hv : 0 < v) (hν : 2 < ν)
    (hW : ∀ n, Measurable[F (n+1)] (W n))
    (hvariance : ∀ n, μ[(fun ω => W n ω^2) | F n] =ᵐ[μ] fun _ => v)
    (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ n, Measurable[F n] (c n))
    (hconditional : ∀ n S, MeasurableSet[F n] S →
      (∫⁻ ω in S, ENNReal.ofReal (|W n ω|^ν) ∂μ) ≤ ∫⁻ ω in S, c n ω ∂μ)
    (hbounded : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n, c n ω ≤ ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => (∑ j ∈ Finset.range N, W j ω^2) / N) atTop (𝓝 v) := by
  apply noise_square_mean_of_local_conditional_moments F W v ν (min (ν/2) 2) hv
  · exact lt_min (by linarith) (by norm_num)
  · exact min_le_right _ _
  · have h := min_le_left (ν/2) (2:ℝ); linarith
  · exact hW
  · exact hvariance
  · exact hc
  · exact hconditional
  · exact hbounded

end GramCov.NoiseSquare

namespace GramCov.NoiseSquare

open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- latex/main.tex:144-180: complete-reference filtration and source time index.
theorem paper_noise_square_strong_law
    (reference innovation : ℕ → Ω → ℝ)
    (hr : ∀ n, Measurable (reference n)) (hw : ∀ n, Measurable (innovation n))
    (v ν : ℝ) (hv : 0 < v) (hν : 2 < ν)
    (hvariance : ∀ n, μ[(fun ω => innovation n ω^2) |
      fullReferenceFiltration reference innovation hr hw n] =ᵐ[μ] fun _ => v)
    (c : ℕ → Ω → ℝ≥0∞)
    (hc : ∀ n, Measurable[fullReferenceFiltration reference innovation hr hw n] (c n))
    (hconditional : ∀ n S, MeasurableSet[fullReferenceFiltration reference innovation hr hw n] S →
      (∫⁻ ω in S, ENNReal.ofReal (|innovation n ω|^ν) ∂μ) ≤ ∫⁻ ω in S, c n ω ∂μ)
    (hbounded : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n, c n ω ≤ ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ, Tendsto (fun N =>
      (∑ j ∈ Finset.range N, physicalNoise innovation (j+1) ω^2) / N) atTop (𝓝 v) := by
  simpa only [physicalNoise] using noise_square_strong_law
    (fullReferenceFiltration reference innovation hr hw) innovation v ν hv hν
    (full_reference_innovation_measurable reference innovation hr hw)
    hvariance c hc hconditional hbounded

end GramCov.NoiseSquare
