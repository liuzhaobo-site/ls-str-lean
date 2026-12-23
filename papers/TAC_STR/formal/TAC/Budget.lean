import TAC.ArxScores
import LegacyPaper002.SpectralSum
namespace TAC
open MeasureTheory Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory
-- main.tex 332–339. Project a predictable moment budget back to the starting field.
theorem project_budget {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (F : Filtration ℕ m) (X : ℕ → Ω → ℝ≥0∞)
    (hX : ∀ i, Measurable (X i)) (B : Ω → ℝ≥0∞) (hB : Measurable[F 0] B)
    (hb : ∀ᵐ ω ∂μ, ∑' i, positiveConditionalMoment (F i) μ (X i) ω ≤ B ω) :
    ∀ᵐ ω ∂μ, ∑' i, positiveConditionalMoment (F 0) μ (X i) ω ≤ B ω := by
  have h := positive_moment_le_of_integrals (F 0) μ (F.le 0) (fun ω => ∑' i, X i ω)
    B (Measurable.ennreal_tsum hX) hB (by
      intro S hS
      refine le_trans ?_ (lintegral_mono_ae (ae_restrict_of_ae hb))
      rw [lintegral_tsum (fun n => (hX n).aemeasurable),
        lintegral_tsum (fun n => ((positive_moment_measurable (F n) μ (X n)).mono
          (F.le n) le_rfl).aemeasurable)]
      exact le_of_eq (tsum_congr fun n =>
        (positive_moment_set_integral (F n) μ (F.le n) _ (hX n) S
          (F.mono (Nat.zero_le n) _ hS)).symm))
  filter_upwards [positive_moment_tsum _ μ (F.le 0) X hX,h] with ω he hu
  exact he.symm.le.trans hu

-- main.tex 334–337. Right endpoint rule for the predictable denominator.
theorem budget_step (p x y : ℝ) (hp : 1 < p) (hx : 0 < x) (hxy : x ≤ y) :
    (y-x) / y^p ≤ (x^(1-p) - y^(1-p))/(p-1) := by
  rcases hxy.eq_or_lt with rfl|hlt
  · simp
  have hd (z : ℝ) (hz : 0 < z) :
      HasDerivAt (fun a : ℝ => a^(1-p)) ((1-p)*z^(-p)) z := by
    simpa only [show 1-p-1 = -p by ring] using
      (Real.hasDerivAt_rpow_const (x := z) (p := 1-p) (Or.inl hz.ne'))
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope (fun a : ℝ => a^(1-p))
    (fun a => (1-p)*a^(-p)) hlt
    (fun a ha => (hd a (hx.trans_le ha.1)).continuousAt.continuousWithinAt)
    (fun a ha => hd a (hx.trans ha.1))
  have hm := Real.rpow_le_rpow_of_nonpos (hx.trans hz.1) hz.2.le (by linarith : -p ≤ 0)
  rw [eq_div_iff (by linarith : y-x ≠ 0)] at h
  rw [le_div_iff₀ (by linarith : 0 < p-1),div_eq_mul_inv,← Real.rpow_neg (hx.trans hlt).le]
  nlinarith only [h,mul_le_mul_of_nonneg_left hm (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hp.le))]

theorem budget_total (p : ℝ) (hp : 1 < p) (D : ℕ → ℝ) (h0 : 0 < D 0) (hm : Monotone D) :
    (∑' j : ℕ, ENNReal.ofReal ((D (j+1)-D j) / D (j+1)^p)) ≤
    ENNReal.ofReal ((D 0)^(1-p)/(p-1)) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  have hd (j : ℕ) : 0 < D j := h0.trans_le (hm (Nat.zero_le j))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
    div_nonneg (sub_nonneg.mpr (hm (Nat.le_succ j))) (Real.rpow_nonneg (hd _).le p))]
  apply ENNReal.ofReal_le_ofReal
  refine (Finset.sum_le_sum fun i _ => budget_step p _ _ hp (hd i) (hm (Nat.le_succ i))).trans ?_
  rw [← Finset.sum_div,Finset.sum_range_sub' (fun i => D i ^ (1-p))]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (hd _).le _)) (by linarith)

-- main.tex 332–339. No deterministic bound on the cumulative predictable moments.
theorem normalized_budget {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (F : Filtration ℕ m) (X : ℕ → Ω → ℝ≥0∞)
    (hX : ∀ i, Measurable (X i)) (D : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable[F i] (D (i+1)))
    (hD : ∀ ω, Monotone (fun i => D i ω)) (L : ℝ) (hL : 0 < L) (hd : ∀ ω, D 0 ω = L)
    (p : ℝ) (hp : 1 < p)
    (hb : ∀ i, ∀ᵐ ω ∂μ, positiveConditionalMoment (F i) μ (X i) ω ≤
      ENNReal.ofReal (D (i+1) ω - D i ω)) :
    ∀ᵐ ω ∂μ, ∑' i, positiveConditionalMoment (F 0) μ
      (fun x => ENNReal.ofReal ((D (i+1) x ^ p)⁻¹) * X i x) ω ≤
      ENNReal.ofReal (L^(1-p)/(p-1)) := by
  let W := fun i x => ENNReal.ofReal ((D (i+1) x ^ p)⁻¹)
  have hw (i) : Measurable[F i] (W i) := ((hm i).pow_const p).inv.ennreal_ofReal
  refine project_budget μ F (fun i x => W i x * X i x)
    (fun i => ((hw i).mono (F.le i) le_rfl).mul (hX i)) (fun _ => _) measurable_const ?_
  have ha := ae_all_iff.mpr fun i => positive_moment_pullout (F i) μ (F.le i) (X i) (W i) (hX i) (hw i)
  filter_upwards [ha,ae_all_iff.mpr hb] with ω he hu
  have h0 : 0 < D 0 ω := (hd ω).symm ▸ hL
  have ht := budget_total p hp (fun i => D i ω) h0 (hD ω)
  simp only [hd ω] at ht
  refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) ht
  rw [he i]
  refine (mul_le_mul_left' (hu i) (W i ω)).trans ?_
  have hpos : 0 < D (i+1) ω := h0.trans_le (hD ω (Nat.zero_le _))
  unfold W
  rw [← ENNReal.ofReal_mul (by positivity),div_eq_mul_inv,mul_comm]

-- main.tex 332–339. Apply the projected budget to the stopped differences.
theorem predictable_event {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) {d : ℕ} (Y : ℕ → Ω → Vec d)
    (hY : ∀ i, Measurable[F (i+1)] (Y i)) (D : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable[F i] (D (i+1)))
    (hD : ∀ ω, Monotone (fun i => D i ω)) (L : ℝ) (hL : 0 < L) (hd : ∀ ω, D 0 ω = L)
    (p δ : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (hδ : 0 < δ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, positiveConditionalMoment (F i) μ
      (fun x => ENNReal.ofReal (‖WithLp.toLp 2 (Y i x)‖ ^ p)) ω ≤
      ENNReal.ofReal (D (i+1) ω - D i ω))
    (hs : (d : ℝ≥0∞) * (ENNReal.ofReal (smallConstant p) *
      ENNReal.ofReal (L^(1-p)/(p-1))) ≤ ENNReal.ofReal ((δ^3/2)^p/24)) :
    let X := fun i x => (D (i+1) x)⁻¹ • Y i x
    (∀ i, Integrable (X i) μ) → (∀ i, μ[X i | F i] =ᵐ[μ] fun _ => 0) →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ 1/24) ∧
      ∀ ω ∉ E, ∀ n, ‖∑ i ∈ Finset.range n, WithLp.toLp 2 (Y i ω)‖ ≤ δ^3 * D n ω := by
  intro X hi hz
  have hx (i) : Measurable[F (i+1)] (X i) :=
    (((hm i).mono (F.mono (Nat.le_succ i)) le_rfl).inv.smul (hY i))
  have hpos (i ω) : 0 < D i ω := (hL.trans_eq (hd ω).symm).trans_le (hD ω (Nat.zero_le _))
  have ht := normalized_budget μ F _ (fun i =>
    ((euclidean_norm_measurable _ ((hY i).mono (F.le _) le_rfl)).pow_const p).ennreal_ofReal)
    D hm hD L hL hd p hp hb
  have heq (j : ℕ) (x : Ω) :
      ENNReal.ofReal (‖WithLp.toLp 2 (X j x)‖ ^ p) =
        ENNReal.ofReal ((D (j+1) x ^ p)⁻¹) * ENNReal.ofReal (‖WithLp.toLp 2 (Y j x)‖ ^ p) := by
    have h := hpos (j+1) x
    rw [show WithLp.toLp 2 (X j x) = (D (j+1) x)⁻¹ • WithLp.toLp 2 (Y j x) from rfl,
      norm_smul,Real.norm_of_nonneg (by positivity),Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow h.le,ENNReal.ofReal_mul (by positivity)]
  have hbudget := arx_budget_event (μ := μ) F X hx hi hz p hp hp2 δ hδ (by
    simp_rw [heq]
    filter_upwards [ht] with ω h using
      (mul_le_mul_left' (mul_le_mul_left' h _) _).trans hs)
  obtain ⟨E,hE,hprob,hgood⟩ := hbudget
  refine ⟨E,hE,hprob,fun ω hω n => ?_⟩
  have hh := hgood ω hω (fun i => D i ω) (hD ω) (hpos _ _).le n
  have ha (j : ℕ) : D (j+1) ω • WithLp.toLp 2 (X j ω) = WithLp.toLp 2 (Y j ω) :=
    smul_inv_smul₀ (hpos _ _).ne' _
  simpa only [ha] using hh

-- main.tex 332–339. Normalization preserves the martingale difference property.
theorem normalize_difference {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} (F : MeasurableSpace Ω) (hf : F ≤ m)
    (Y : Ω → Vec d) (hi : Integrable Y μ) (hz : μ[Y | F] =ᵐ[μ] fun _ => 0)
    (D : Ω → ℝ) (hm : Measurable[F] D) (L : ℝ) (hL : 0 < L) (hd : ∀ ω, L ≤ D ω) :
    let X := fun x => (D x)⁻¹ • Y x
    Integrable X μ ∧ μ[X | F] =ᵐ[μ] fun _ => 0 := by
  intro X
  letI : MeasurableSpace Ω := m
  have hx : Integrable X μ := by
    apply (hi.norm.const_mul L⁻¹).mono' (((hm.mono hf le_rfl).inv.aestronglyMeasurable).smul
      hi.aestronglyMeasurable)
    filter_upwards with ω
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hL.le.trans (hd ω)))]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hL (hd ω) |>.trans_eq
      (one_div L)) (norm_nonneg _) |>.trans' (by simp)
  refine ⟨hx,?_⟩
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hf hx
    (fun S _ _ => (integrable_zero _ _ _).integrableOn) _ aestronglyMeasurable_const
  intro S hS _
  rw [integral_zero]
  ext i
  let T : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hy : μ[(fun x => T (Y x)) | F] =ᵐ[μ] fun _ => 0 := by
    symm
    apply ae_eq_condExp_of_forall_setIntegral_eq hf (T.integrable_comp hi)
      (fun S _ _ => (integrable_zero _ _ _).integrableOn) _ aestronglyMeasurable_const
    intro U hU _
    rw [T.integral_comp_comm hi.restrict,← setIntegral_condExp hf hi hU,
      integral_congr_ae (ae_restrict_of_ae hz),integral_zero,integral_zero,map_zero]
  have hmul : Integrable ((fun x => (D x)⁻¹) * (fun x => T (Y x))) μ := T.integrable_comp hx
  have hu := condExp_mul_of_stronglyMeasurable_left hm.inv.stronglyMeasurable hmul (T.integrable_comp hi)
  change T 0 = T (∫ x in S, X x ∂μ)
  rw [← T.integral_comp_comm hx.restrict,map_zero]
  change 0 = ∫ x in S, ((fun x => (D x)⁻¹) * (fun x => T (Y x))) x ∂μ
  rw [← setIntegral_condExp hf hmul hS, integral_congr_ae (ae_restrict_of_ae hu)]
  symm
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae hy] with ω h using by simp [h]

-- main.tex 332–339. The denominator includes the current predictable increment.
theorem predictable_stopped {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) {d : ℕ} (Y : ℕ → Ω → Vec d)
    (hY : ∀ i, Measurable[F (i+1)] (Y i)) (hi : ∀ i, Integrable (Y i) μ)
    (hz : ∀ i, μ[Y i | F i] =ᵐ[μ] fun _ => 0) (D : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable[F i] (D (i+1)))
    (hD : ∀ ω, Monotone (fun i => D i ω)) (L : ℝ) (hL : 0 < L) (hd : ∀ ω, D 0 ω = L)
    (p δ : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (hδ : 0 < δ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, positiveConditionalMoment (F i) μ
      (fun x => ENNReal.ofReal (‖WithLp.toLp 2 (Y i x)‖ ^ p)) ω ≤
      ENNReal.ofReal (D (i+1) ω - D i ω))
    (hs : (d : ℝ≥0∞) * (ENNReal.ofReal (smallConstant p) *
      ENNReal.ofReal (L^(1-p)/(p-1))) ≤ ENNReal.ofReal ((δ^3/2)^p/24)) :
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ 1/24) ∧
      ∀ ω ∉ E, ∀ n, ‖∑ i ∈ Finset.range n, WithLp.toLp 2 (Y i ω)‖ ≤ δ^3 * D n ω := by
  have hu (i) := normalize_difference μ (F i) (F.le i) (Y i) (hi i) (hz i)
    (D (i+1)) (hm i) L hL (fun ω => (hd ω).symm.le.trans (hD ω (Nat.zero_le _)))
  exact predictable_event μ F Y hY D hm hD L hL hd p δ hp hp2 hδ hb hs
    (fun i => (hu i).1) (fun i => (hu i).2)
end TAC
