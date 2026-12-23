import TAC.High12
set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology

namespace TAC.MartingaleBounds

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

-- main.tex 672–684 (eq:fixedscore), p > 2. The Euclidean norm contributes a
-- dimension factor. All moments are extended, including the infinite sum.
theorem high_vector_of_scalar {d : ℕ} (F : Filtration ℕ mΩ) (X : ℕ → Ω → Vec d)
    (hX : ∀ n, Measurable[F (n+1)] (X n)) (hI : ∀ n, Integrable (X n) μ)
    (hm : ∀ n, μ[X n | F n] =ᵐ[μ] fun _ => 0)
    (p : ℝ) (hp : 2 < p) (C : ℝ)
    (hscalar : ∀ {g : ℕ → Ω → ℝ}, Martingale g F μ → (∀ ω, g 0 ω = 0) →
      positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ,
        ENNReal.ofReal (|g n ω| ^ p)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal C * (∑' j : ℕ,
          (positiveConditionalMoment (F 0) μ
            (fun x => ENNReal.ofReal (|increment g j x| ^ p)) ω) ^ (2/p)) ^ (p/2)) :
    positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ,
      ENNReal.ofReal (‖WithLp.toLp 2 (differenceSum X n ω)‖ ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal ((d : ℝ) ^ (p/2-1)) *
        ((d : ℝ≥0∞) * (ENNReal.ofReal C * (∑' j : ℕ,
        (positiveConditionalMoment (F 0) μ
          (fun x => ENNReal.ofReal (‖WithLp.toLp 2 (X j x)‖ ^ p)) ω) ^ (2/p)) ^ (p/2))) := by
  let f := differenceSum X
  have hf : Martingale f F μ := difference_martingale F X
    (fun n => (hX n).stronglyMeasurable) hI hm
  let Y : Fin d → Ω → ℝ≥0∞ := fun i ω => ⨆ n : ℕ, ENNReal.ofReal (|f n ω i| ^ p)
  let B : ℕ → Ω → ℝ≥0∞ := fun j => positiveConditionalMoment (F 0) μ
    (fun x => ENNReal.ofReal (‖WithLp.toLp 2 (X j x)‖ ^ p))
  have hc (i : Fin d) : positiveConditionalMoment (F 0) μ (Y i) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal C * (∑' j, B j ω ^ (2/p)) ^ (p/2) := by
    have hcoord := hscalar (coordinate_martingale hf i)
      (fun ω => by simp [f, differenceSum])
    have he (j : ℕ) (x : Ω) : increment (fun n ω => f n ω i) j x = X j x i :=
      congrFun (difference_sum_increment X j x) i
    simp only [he] at hcoord
    have hle (j : ℕ) : positiveConditionalMoment (F 0) μ
        (fun x => ENNReal.ofReal (|X j x i| ^ p)) ≤ᵐ[μ] B j := by
      have hme := (hX j).mono (F.le (j+1)) le_rfl
      exact positive_moment_mono (F 0) μ (F.le 0) _ _
        ((continuous_abs.measurable.comp ((measurable_pi_apply i).comp hme)).pow_const p).ennreal_ofReal
        ((euclidean_norm_measurable _ hme).pow_const p).ennreal_ofReal
        (ae_of_all μ fun x => ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (abs_nonneg _) (euclidean_coordinate_abs_le (X j x) i) (by linarith)))
    filter_upwards [hcoord, ae_all_iff.mpr hle] with ω h1 h2
    refine h1.trans (mul_le_mul_left' (ENNReal.rpow_le_rpow
      (ENNReal.tsum_le_tsum fun j => ENNReal.rpow_le_rpow (h2 j) ?_) ?_) _)
    · exact div_nonneg (by norm_num) (by linarith)
    · linarith
  have hfm (n : ℕ) := (hf.stronglyMeasurable n).measurable.mono (F.le n) le_rfl
  have hY (i : Fin d) : Measurable (Y i) := Measurable.iSup fun n =>
    ((continuous_abs.measurable.comp ((measurable_pi_apply i).comp (hfm n))).pow_const p).ennreal_ofReal
  have hV : Measurable (fun ω => ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2 (f n ω)‖ ^ p)) :=
    Measurable.iSup fun n => ((euclidean_norm_measurable _ (hfm n)).pow_const p).ennreal_ofReal
  have hsum := positive_moment_finset_sum Finset.univ (F 0) μ (F.le 0) Y hY

  let D := ENNReal.ofReal ((d : ℝ) ^ (p/2-1))
  have hsm := Finset.measurable_sum Finset.univ (fun i _ => hY i)
  have hmul := positive_moment_pullout (F 0) μ (F.le 0) _ (fun _ => D) hsm measurable_const
  have hmono := positive_moment_mono (F 0) μ (F.le 0) _ _ hV
    (measurable_const.mul hsm) (ae_of_all μ (vector_supremum_power_bound f p hp))
  filter_upwards [hsum,hmul,hmono,ae_all_iff.mpr hc] with ω hs hm' hle hbound
  rw [hm',hs] at hle
  have ht := hle.trans (mul_le_mul_left' (Finset.sum_le_sum (fun i _ => hbound i)) _)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using ht


-- main.tex 675–684, eq:fixedscore. Take the p-th root and combine both
-- ranges, including p = 2, with a finite constant independent of the data.
theorem fixedscore_of_scalar (d : ℕ) (p : ℝ) (hp : 1 < p) (C : ℝ)
    (hscalar : 2 < p → ∀ {F : Filtration ℕ mΩ} {g : ℕ → Ω → ℝ},
      Martingale g F μ → (∀ ω, g 0 ω = 0) →
      positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ,
        ENNReal.ofReal (|g n ω| ^ p)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal C * (∑' j : ℕ,
          (positiveConditionalMoment (F 0) μ
            (fun x => ENNReal.ofReal (|increment g j x| ^ p)) ω) ^ (2/p)) ^ (p/2)) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (F : Filtration ℕ mΩ) (X : ℕ → Ω → Vec d),
      (∀ n, Measurable[F (n+1)] (X n)) → (∀ n, Integrable (X n) μ) →
      (∀ n, μ[X n | F n] =ᵐ[μ] fun _ => 0) →
      ∀ᵐ ω ∂μ, (positiveConditionalMoment (F 0) μ (fun x => ⨆ n : ℕ,
        ENNReal.ofReal (‖WithLp.toLp 2 (differenceSum X n x)‖ ^ p)) ω) ^ (1/p) ≤
        K * (∑' j : ℕ, ((positiveConditionalMoment (F 0) μ
          (fun x => ENNReal.ofReal (‖WithLp.toLp 2 (X j x)‖ ^ p)) ω) ^ (1/p)) ^
            (min p 2)) ^ (1/min p 2) := by
  have hp0 : 0 < p := by linarith
  have hr : 0 ≤ 1/p := by positivity
  rcases le_or_gt p 2 with h | h
  · refine ⟨((d : ℝ≥0∞) * ENNReal.ofReal (smallConstant p)) ^ (1/p),
      ENNReal.rpow_ne_top_of_nonneg hr (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top),?_⟩
    intro F X hX hI hm
    filter_upwards [small_vector F X hX hI hm p hp h] with ω hw
    simpa only [min_eq_left h, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ hr, mul_assoc]
      using ENNReal.rpow_le_rpow hw hr
  · let A := ENNReal.ofReal ((d : ℝ) ^ (p/2-1))
    refine ⟨(A * ((d : ℝ≥0∞) * ENNReal.ofReal C)) ^ (1/p),
      ENNReal.rpow_ne_top_of_nonneg hr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)),?_⟩
    intro F X hX hI hm
    filter_upwards [high_vector_of_scalar F X hX hI hm p h C (hscalar h)] with ω hw
    simpa only [min_eq_right h.le, ENNReal.mul_rpow_of_nonneg _ _ hr, ← ENNReal.rpow_mul,
      show 1/p*2=2/p by ring, show p/2*(1/p)=1/2 by field_simp, mul_assoc, A]
      using ENNReal.rpow_le_rpow hw hr

-- main.tex 675–684. Applies in particular to r = s/2, 2, s.
theorem fixedscore (d : ℕ) (p : ℝ) (hp : 1 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (F : Filtration ℕ mΩ) (X : ℕ → Ω → Vec d),
      (∀ n, Measurable[F (n+1)] (X n)) → (∀ n, Integrable (X n) μ) →
      (∀ n, μ[X n | F n] =ᵐ[μ] fun _ => 0) →
      ∀ᵐ ω ∂μ, (positiveConditionalMoment (F 0) μ (fun x => ⨆ n : ℕ,
        ENNReal.ofReal (‖WithLp.toLp 2 (differenceSum X n x)‖ ^ p)) ω) ^ (1/p) ≤
        K * (∑' j : ℕ, ((positiveConditionalMoment (F 0) μ
          (fun x => ENNReal.ofReal (‖WithLp.toLp 2 (X j x)‖ ^ p)) ω) ^ (1/p)) ^
            (min p 2)) ^ (1/min p 2) := by
  exact fixedscore_of_scalar d p hp (highConstant p) (fun h _ _ hf h0 => high_scalar hf h0 p h)

end TAC.MartingaleBounds
