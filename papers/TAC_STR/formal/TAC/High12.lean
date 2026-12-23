import TAC.Martingale
import TAC.HighAlgebra12
import Paper.MartingaleMoment
open Real MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment GramCov.AuxiliaryScore
open scoped ENNReal ProbabilityTheory Topology
namespace TAC.MartingaleBounds
set_option maxHeartbeats 2000000
set_option autoImplicit false

-- main.tex 675–683, eq:fixedscore. A scaled Taylor bound at one step,
-- valid even if some of the conditional moments are infinite.
noncomputable def stepCost (p R : ℝ) := taylorConstant p / R^2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}

noncomputable def highMoment (p : ℝ) (U : Ω → ℝ) := fun x => ENNReal.ofReal (|U x| ^ p)

theorem high_step (hf : Martingale f F μ) (p R : ℝ) (hp : 2 < p) (hR : 0 < R) (j : ℕ) :
    positiveConditionalMoment (F 0) μ (highMoment p (f (j+1))) ≤ᵐ[μ] fun ω =>
      ENNReal.ofReal (1+stepCost p R) * positiveConditionalMoment (F 0) μ (highMoment p (f j)) ω +
      ENNReal.ofReal (stepCost p R*(R^p+R^2)) *
        positiveConditionalMoment (F 0) μ (highMoment p (increment f j)) ω := by
  have hp0 : 0 < p := by linarith
  have ht := taylor_constant_pos p hp
  have hc : 0 < stepCost p R := div_pos ht (sq_pos_of_pos hR)
  have hm (k) := (hf.stronglyMeasurable k).measurable.mono (F.le k) le_rfl
  have hd : Measurable (increment f j) := (hm (j+1)).sub (hm j)
  have hmom {U : Ω → ℝ} (h : Measurable U) : Measurable (highMoment p U) :=
    ((continuous_abs.measurable.comp h).pow_const p).ennreal_ofReal
  apply positive_moment_le_of_integrals (F 0) μ (F.le 0) _ _ (hmom (hm (j+1)))
    ((measurable_const.mul (positive_moment_measurable _ _ _)).add
      (measurable_const.mul (positive_moment_measurable _ _ _)))
  intro S hS
  rw [lintegral_add_left (measurable_const.mul ((positive_moment_measurable _ _ _).mono (F.le 0) le_rfl)),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    positive_moment_set_integral _ _ (F.le 0) _ (hmom (hm j)) S hS,
    positive_moment_set_integral _ _ (F.le 0) _ (hmom hd) S hS]
  by_cases ha : (∫⁻ x in S, highMoment p (f j) x ∂μ) = ⊤
  · rw [ha,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne',top_add]; exact le_top
  by_cases hb : (∫⁻ x in S, highMoment p (increment f j) x ∂μ) = ⊤
  · rw [hb,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne',add_top]; exact le_top
  have hLp {U : Ω → ℝ} (h : Measurable U) (hfin : (∫⁻ x in S, highMoment p U x ∂μ) ≠ ⊤) :
      MemLp U (ENNReal.ofReal p) (μ.restrict S) := by
    have hi : Integrable (fun x => |U x| ^ p) (μ.restrict S) :=
      ⟨((continuous_abs.measurable.comp h).pow_const p).aestronglyMeasurable,
       (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)).mpr
         (lt_top_iff_ne_top.mpr hfin)⟩
    apply (integrable_norm_rpow_iff h.aestronglyMeasurable
      (by simp [hp0]) ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using hi
  have hA := hLp (hm j) ha
  have hB := hLp hd hb
  have he : (fun ω => f j ω + increment f j ω) = f (j+1) := by
    funext ω; dsimp [increment]; ring
  have hC : MemLp (f (j+1)) (ENNReal.ofReal p) (μ.restrict S) := by
    rw [← he]
    exact hA.add hB
  have hid {U : Ω → ℝ} (h : MemLp U (ENNReal.ofReal p) (μ.restrict S)) :
      ENNReal.ofReal (∫ x in S, |U x| ^ p ∂μ) = ∫⁻ x in S, highMoment p U x ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (absolute_power_integrable hp0 h)
      (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)
  rw [← hid hA,← hid hB,← hid hC,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add
      (mul_nonneg (by positivity) (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _))
      (mul_nonneg (by positivity) (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _))]
  apply ENNReal.ofReal_le_ofReal
  have hx := martingale_power_step (F j) (F.le j) hp _ _
    (hf.stronglyMeasurable j).measurable hA hB (increment_mean (martingale_restrict_initial hf S hS) j)
  simp_rw [show ∀ ω, f j ω + increment f j ω = f (j+1) ω from congrFun he] at hx
  have hy := integrated_scaled_mixed_power (μ.restrict S) p R hp hR _ _ hA hB
  have hz := mul_le_mul_of_nonneg_left hy hc.le
  have hcost : stepCost p R * R^2 = taylorConstant p := div_mul_cancel₀ _ (by positivity)
  rw [← mul_assoc,hcost] at hz
  apply hx.trans
  have hz' := congrArg (fun c => c * (∫ ω in S, |increment f j ω| ^ p ∂μ)) hcost
  dsimp only at hz'
  linarith only [hz,hz']

-- main.tex 675–683. Sum the bounds for the squared conditional norms
-- before applying Doob under restriction to each initially measurable set.
theorem high_scalar_of_step (hf : Martingale f F μ) (h0 : ∀ ω, f 0 ω = 0)
    (p : ℝ) (hp : 2 < p) (W : ℝ≥0∞) (hw : W ≠ ⊤)
    (halg : ∀ A B C : ℝ≥0∞, (∀ n : ℕ, C ≤ ENNReal.ofReal (1+stepCost p (n+1)) * A +
      ENNReal.ofReal (stepCost p (n+1)*(((n:ℝ)+1)^p+((n:ℝ)+1)^2))*B) →
      C^(2/p) ≤ A^(2/p) + W*B^(2/p)) :
    positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ,
      ENNReal.ofReal (|f n ω| ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (((p/(p-1))^p) * W.toReal^(p/2)) * (∑' j : ℕ,
        (positiveConditionalMoment (F 0) μ (fun x => ENNReal.ofReal (|increment f j x| ^ p)) ω) ^ (2/p)) ^ (p/2) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < 2/p := by positivity
  let M : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal ((Doob.runMax (fun j x => |f j x|) n ω) ^ p)
  let A := fun j => positiveConditionalMoment (F 0) μ (highMoment p (f j))
  let B := fun j => positiveConditionalMoment (F 0) μ (highMoment p (increment f j))
  have hA (n : ℕ) : ∀ᵐ ω ∂μ, A n ω ^ (2/p) ≤ W * ∑ j ∈ Finset.range n, B j ω ^ (2/p) := by
    induction n with
    | zero =>
      filter_upwards [positive_moment_const (F 0) μ (F.le 0) 0] with ω h
      have he : highMoment p (f 0) = fun _ => 0 := by
        funext x; simp [highMoment,h0,Real.zero_rpow hp0.ne']
      dsimp only [A]
      rw [he,h,ENNReal.zero_rpow_of_pos hp2]
      exact bot_le
    | succ n ih =>
      filter_upwards [ih,ae_all_iff.mpr (fun k : ℕ => high_step hf p ((k:ℝ)+1) hp (by positivity) n)] with ω h h'
      rw [Finset.sum_range_succ,mul_add]
      exact (halg (A n ω) (B n ω) _ h').trans (add_le_add_right h _)
  have hM (n : ℕ) : Measurable (M n) :=
    ((Doob.runMax_measurable (Doob.absolute_martingale_submartingale hf) n).pow_const p).ennreal_ofReal
  have hmono : Monotone M := by
    intro n k hnk ω
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow (Doob.runMax_nonneg (fun _ _ => abs_nonneg _) _ _) _ (by linarith)
    exact Finset.sup'_mono _ (Finset.range_mono (Nat.succ_le_succ hnk)) _
  have hD (n : ℕ) : positiveConditionalMoment (F 0) μ (M n) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal ((p/(p-1))^p) * A n ω := by
    apply positive_moment_le_of_integrals (F 0) μ (F.le 0) _ _ (hM n)
      (measurable_const.mul (positive_moment_measurable _ _ _))
    intro S hS
    have hm : Measurable (highMoment p (f n)) :=
      ((continuous_abs.measurable.comp ((hf.stronglyMeasurable n).measurable.mono (F.le n) le_rfl)).pow_const p).ennreal_ofReal
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,positive_moment_set_integral _ _ (F.le 0) _ hm S hS]
    exact Doob.martingale_max_moment (martingale_restrict_initial hf S hS) (by linarith : 1 < p) n
  have hB (n : ℕ) : positiveConditionalMoment (F 0) μ (M n) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (((p/(p-1))^p) * W.toReal^(p/2)) * (∑' j, B j ω ^ (2/p)) ^ (p/2) := by
    filter_upwards [hD n,hA n] with ω hd ha
    rw [ENNReal.ofReal_mul (rpow_nonneg (div_nonneg hp0.le (by linarith)) _),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_toReal hw,
      mul_assoc,← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    apply hd.trans
    apply mul_le_mul_left'
    have hu : A n ω ^ (2/p) ≤ W * ∑' j, B j ω ^ (2/p) :=
      ha.trans (mul_le_mul_left' (ENNReal.sum_le_tsum _) _)
    have hh := ENNReal.rpow_le_rpow hu (by positivity : 0 ≤ p/2)
    rwa [← ENNReal.rpow_mul,show 2/p*(p/2)=1 by field_simp,ENNReal.rpow_one] at hh
  have hall := positive_moment_iSup_le (F 0) μ (F.le 0) M hM hmono _
    (measurable_const.mul ((Measurable.ennreal_tsum (fun _ =>
      (positive_moment_measurable (F 0) μ _).pow_const _)).pow_const _)) hB
  have hS (n : ℕ) : Measurable (fun ω => ENNReal.ofReal (|f n ω| ^ p)) :=
    ((continuous_abs.measurable.comp ((hf.stronglyMeasurable n).measurable.mono (F.le n) le_rfl)).pow_const p).ennreal_ofReal
  have hle := positive_moment_mono (F 0) μ (F.le 0) _ _ (Measurable.iSup hS)
    (Measurable.iSup hM) (ae_of_all μ fun ω => iSup_le fun n => le_iSup_of_le n
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (by
        exact Finset.le_sup' (fun j => |f j ω|) (Finset.mem_range.mpr (Nat.lt_succ_self n))) (by linarith))))
  exact hle.trans hall

noncomputable def highConstant (p : ℝ) :=
  ((p/(p-1))^p) * (stepWeight p).toReal^(p/2)

-- main.tex 675–683. Conditional scalar inequality for every p > 2.
theorem high_scalar (hf : Martingale f F μ) (h0 : ∀ ω, f 0 ω = 0)
    (p : ℝ) (hp : 2 < p) :
    positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ,
      ENNReal.ofReal (|f n ω| ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (highConstant p) * (∑' j : ℕ,
        (positiveConditionalMoment (F 0) μ (fun x => ENNReal.ofReal (|increment f j x| ^ p)) ω) ^ (2/p)) ^ (p/2) :=
  high_scalar_of_step hf h0 p hp (stepWeight p) (weight_finite p) (high_algebra p hp)

end TAC.MartingaleBounds
