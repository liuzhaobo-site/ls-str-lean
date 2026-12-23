import LegacyPaper002.PredictableMoment
import Mathlib.Analysis.MeanInequalitiesPow

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
namespace Paper002.Moment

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

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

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

theorem small_terminal_sum [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hf : Martingale f F μ)
    (hzero : ∀ ω, f 0 ω = 0) (hLp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (N : ℕ) :
    (∫ ω, |f N ω| ^ p ∂μ) ≤ 2 * p * ∑ n ∈ Finset.range N, ∫ ω, |increment f n ω| ^ p ∂μ := by
  induction N with
  | zero => simp [hzero, Real.zero_rpow (by linarith : p ≠ 0)]
  | succ N ih =>
    have h := small_martingale_power_step (F N) (F.le N) hp hp2 (f N) (increment f N)
      (hf.stronglyMeasurable N).measurable (hLp N) ((hLp (N + 1)).sub (hLp N)) (increment_mean hf N)
    have he : ∀ ω, f N ω + increment f N ω = f (N + 1) ω := by intro ω; dsimp [increment]; ring
    simp_rw [he] at h
    have hh := h.trans (add_le_add_right ih _)
    rw [Finset.sum_range_succ]
    nlinarith only [hh]

noncomputable def smallConstant (p : ℝ) : ℝ := 2 * p * (p / (p - 1)) ^ p

theorem small_constant_pos {p : ℝ} (hp : 1 < p) : 0 < smallConstant p := by
  dsimp [smallConstant]
  exact mul_pos (mul_pos (by norm_num) (by linarith)) (Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) p)

theorem small_maximal_integral [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hf : Martingale f F μ)
    (hzero : ∀ ω, f 0 ω = 0) (hLp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (N : ℕ) :
    (∫ ω, (Doob.runMax (fun n ω => |f n ω|) N ω) ^ p ∂μ) ≤
      smallConstant p * ∑ n ∈ Finset.range N, ∫ ω, |increment f n ω| ^ p ∂μ := by
  have hd := real_doob_moment hp hf N (hLp N)
  have ht := small_terminal_sum hp hp2 hf hzero hLp N
  have hD : 0 ≤ (p / (p - 1)) ^ p := Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have h := hd.trans (mul_le_mul_of_nonneg_left ht hD)
  dsimp [smallConstant]
  nlinarith only [h]

theorem finite_prefix_memLp {f : ℕ → Ω → ℝ} {p : ℝ≥0∞}
    (hzero : ∀ ω, f 0 ω = 0) (N : ℕ) :
    (∀ j, j < N → MemLp (increment f j) p μ) → MemLp (f N) p μ := by
  induction N with
  | zero =>
    intro hD
    simpa only [show f 0 = fun _ => 0 from funext hzero] using (MemLp.zero : MemLp (0 : Ω → ℝ) p μ)
  | succ N ih =>
    intro hD
    have hi := ih (fun j hj => hD j (Nat.lt_trans hj (Nat.lt_succ_self N)))
    apply MemLp.ae_eq _ (hi.add (hD N (Nat.lt_succ_self N)))
    filter_upwards with ω
    dsimp [increment]
    ring

theorem small_terminal_finite [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hf : Martingale f F μ)
    (hzero : ∀ ω, f 0 ω = 0) (N : ℕ) :
    (∀ j, j < N → MemLp (increment f j) (ENNReal.ofReal p) μ) →
    (∫ ω, |f N ω| ^ p ∂μ) ≤ 2 * p * ∑ j ∈ Finset.range N, ∫ ω, |increment f j ω| ^ p ∂μ := by
  induction N with
  | zero => intro hD; simp [hzero, Real.zero_rpow (by linarith : p ≠ 0)]
  | succ N ih =>
    intro hD
    have hi := ih (fun j hj => hD j (Nat.lt_trans hj (Nat.lt_succ_self N)))
    have hU := finite_prefix_memLp hzero N (fun j hj => hD j (Nat.lt_trans hj (Nat.lt_succ_self N)))
    have hs := small_martingale_power_step (F N) (F.le N) hp hp2 (f N) (increment f N)
      (hf.stronglyMeasurable N).measurable hU (hD N (Nat.lt_succ_self N)) (increment_mean hf N)
    have he : ∀ ω, f N ω + increment f N ω = f (N + 1) ω := by intro ω; dsimp [increment]; ring
    simp_rw [he] at hs
    have hh := hs.trans (add_le_add_right hi _)
    rw [Finset.sum_range_succ]
    nlinarith only [hh]

theorem small_maximal_finite [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hf : Martingale f F μ)
    (hzero : ∀ ω, f 0 ω = 0) (N : ℕ)
    (hD : ∀ j, j < N → MemLp (increment f j) (ENNReal.ofReal p) μ) :
    (∫ ω, (Doob.runMax (fun n ω => |f n ω|) N ω) ^ p ∂μ) ≤
      smallConstant p * ∑ j ∈ Finset.range N, ∫ ω, |increment f j ω| ^ p ∂μ := by
  have hd := real_doob_moment hp hf N (finite_prefix_memLp hzero N hD)
  have ht := small_terminal_finite hp hp2 hf hzero N hD
  have hR : 0 ≤ (p / (p - 1)) ^ p := Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have h := hd.trans (mul_le_mul_of_nonneg_left ht hR)
  dsimp [smallConstant]
  nlinarith only [h]

theorem small_maximal_lintegral [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hf : Martingale f F μ)
    (hzero : ∀ ω, f 0 ω = 0) (N : ℕ) :
    (∫⁻ ω, ENNReal.ofReal ((Doob.runMax (fun n ω => |f n ω|) N ω) ^ p) ∂μ) ≤
      ENNReal.ofReal (smallConstant p) * ∑ j ∈ Finset.range N,
        ∫⁻ ω, ENNReal.ofReal (|increment f j ω| ^ p) ∂μ := by
  let R := ∑ j ∈ Finset.range N, ∫⁻ ω, ENNReal.ofReal (|increment f j ω| ^ p) ∂μ
  by_cases hR : R = ⊤
  · change _ ≤ ENNReal.ofReal (smallConstant p) * R
    rw [hR, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (small_constant_pos hp)).ne']
    exact le_top
  have hD (j : ℕ) (hj : j < N) : MemLp (increment f j) (ENNReal.ofReal p) μ := by
    have hm : Measurable (increment f j) :=
      ((hf.stronglyMeasurable (j + 1)).measurable.mono (F.le (j + 1)) le_rfl).sub
        ((hf.stronglyMeasurable j).measurable.mono (F.le j) le_rfl)
    have hfin : (∫⁻ ω, ENNReal.ofReal (|increment f j ω| ^ p) ∂μ) < ⊤ := by
      have hl : (∫⁻ ω, ENNReal.ofReal (|increment f j ω| ^ p) ∂μ) ≤ R :=
        Finset.single_le_sum (f := fun j => ∫⁻ ω, ENNReal.ofReal (|increment f j ω| ^ p) ∂μ) (fun _ _ => bot_le) (Finset.mem_range.mpr hj)
      exact hl.trans_lt (lt_top_iff_ne_top.mpr hR)
    have hi : Integrable (fun ω => |increment f j ω| ^ p) μ :=
      ⟨((continuous_abs.measurable.comp hm).pow_const p).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all μ fun ω => Real.rpow_nonneg (abs_nonneg _) _)).mpr hfin⟩
    apply (integrable_norm_rpow_iff hm.aestronglyMeasurable
      (by simp [show 0 < p by linarith]) ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (show 0 ≤ p by linarith)] using hi
  have hmI := maximal_power_integrable hp hf N (finite_prefix_memLp hzero N hD)
  have heL := ofReal_integral_eq_lintegral_ofReal hmI
    (ae_of_all μ fun ω => Real.rpow_nonneg (Doob.runMax_nonneg (fun n ω => abs_nonneg (f n ω)) N ω) _)
  have heR : ENNReal.ofReal (∑ j ∈ Finset.range N, ∫ ω, |increment f j ω| ^ p ∂μ) = R := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro j hj
      exact ofReal_integral_eq_lintegral_ofReal (absolute_power_integrable (by linarith : 0 < p) (hD j (Finset.mem_range.mp hj)))
        (ae_of_all μ fun ω => Real.rpow_nonneg (abs_nonneg _) _)
    · intro j _
      exact integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have h := ENNReal.ofReal_le_ofReal (small_maximal_finite hp hp2 hf hzero N hD)
  rw [heL, ENNReal.ofReal_mul (small_constant_pos hp).le, heR] at h
  exact h

theorem small_conditional_maximal [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hf : Martingale f F μ)
    (hzero : ∀ ω, f 0 ω = 0) (N : ℕ) :
    positiveConditionalMoment (F 0) μ
      (fun ω => ENNReal.ofReal ((Doob.runMax (fun n ω => |f n ω|) N ω) ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (smallConstant p) * ∑ j ∈ Finset.range N,
        positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|increment f j ω| ^ p)) ω := by
  have hmX (j : ℕ) : Measurable (fun ω => ENNReal.ofReal (|increment f j ω| ^ p)) :=
    ((continuous_abs.measurable.comp
      (((hf.stronglyMeasurable (j + 1)).measurable.mono (F.le (j + 1)) le_rfl).sub
        ((hf.stronglyMeasurable j).measurable.mono (F.le j) le_rfl))).pow_const p).ennreal_ofReal
  have hsum : Measurable[F 0] (fun ω => ∑ j ∈ Finset.range N,
      positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|increment f j ω| ^ p)) ω) :=
    Finset.measurable_sum _ (fun j _ => positive_moment_measurable (F 0) μ _)
  apply positive_moment_le_of_integrals (F 0) μ (F.le 0) _ _
    ((Doob.runMax_measurable (Doob.absolute_martingale_submartingale hf) N).pow_const p).ennreal_ofReal
    (measurable_const.mul hsum)
  intro S hS
  have h := small_maximal_lintegral hp hp2 (martingale_restrict_initial hf S hS) hzero N
  calc
    _ ≤ ENNReal.ofReal (smallConstant p) * ∑ j ∈ Finset.range N,
        ∫⁻ ω in S, ENNReal.ofReal (|increment f j ω| ^ p) ∂μ := h
    _ = _ := by
      rw [lintegral_const_mul _ (hsum.mono (F.le 0) le_rfl),
        lintegral_finset_sum _ (fun j _ => (positive_moment_measurable (F 0) μ _).mono (F.le 0) le_rfl)]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact (positive_moment_set_integral (F 0) μ (F.le 0) _ (hmX j) S hS).symm

end Paper002.Moment
