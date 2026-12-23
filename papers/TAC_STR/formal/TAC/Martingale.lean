import LegacyPaper002.DyadicMoment
import Mathlib.Analysis.MeanInequalitiesPow

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology

namespace TAC.MartingaleBounds

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

-- Appendix A, eq:fixedscore. Extended moments also cover unbounded initial data.
theorem small_scalar {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    (hf : Martingale f F μ) (h0 : ∀ ω, f 0 ω = 0)
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) :
    positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ,
      ENNReal.ofReal (|f n ω| ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (smallConstant p) * ∑' j : ℕ,
        positiveConditionalMoment (F 0) μ (fun x => ENNReal.ofReal (|increment f j x| ^ p)) ω := by
  let M : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal ((Doob.runMax (fun j x => |f j x|) n ω) ^ p)
  let B : ℕ → Ω → ℝ≥0∞ := fun j => positiveConditionalMoment (F 0) μ
    (fun x => ENNReal.ofReal (|increment f j x| ^ p))
  have hM (n : ℕ) : Measurable (M n) :=
    ((Doob.runMax_measurable (Doob.absolute_martingale_submartingale hf) n).pow_const p).ennreal_ofReal
  have hmono : Monotone M := by
    intro n k hnk ω
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow (Doob.runMax_nonneg (fun _ _ => abs_nonneg _) _ _) _ (by linarith)
    exact Finset.sup'_mono _ (Finset.range_mono (Nat.succ_le_succ hnk)) _
  have hB (n : ℕ) : positiveConditionalMoment (F 0) μ (M n) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (smallConstant p) * ∑' j, B j ω := by
    filter_upwards [small_conditional_maximal hp hp2 hf h0 n] with ω hm
    refine hm.trans (mul_le_mul_left' ?_ _)
    rw [ENNReal.tsum_eq_iSup_sum]
    exact le_iSup (fun s : Finset ℕ => ∑ j ∈ s, B j ω) (Finset.range n)
  have hall := positive_moment_iSup_le (F 0) μ (F.le 0) M hM hmono _
    (measurable_const.mul (Measurable.ennreal_tsum (fun _ => positive_moment_measurable (F 0) μ _))) hB
  have hS (n : ℕ) : Measurable (fun ω => ENNReal.ofReal (|f n ω| ^ p)) :=
    ((continuous_abs.measurable.comp ((hf.stronglyMeasurable n).measurable.mono (F.le n) le_rfl)).pow_const p).ennreal_ofReal
  have hle := positive_moment_mono (F 0) μ (F.le 0) _ _ (Measurable.iSup hS)
    (Measurable.iSup hM) (ae_of_all μ fun ω => iSup_le fun n => le_iSup_of_le n
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (by
        exact Finset.le_sup' (fun j => |f j ω|) (Finset.mem_range.mpr (Nat.lt_succ_self n))) (by linarith))))
  exact hle.trans hall

theorem small_euclidean {d : ℕ} (x : Vec d) (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) :
    ‖WithLp.toLp 2 x‖ ^ p ≤ ∑ i : Fin d, |x i| ^ p := by
  have he : ‖WithLp.toLp 2 x‖ ^ p = (∑ i : Fin d, x i ^ 2) ^ (p / 2) := by
    rw [show (∑ i : Fin d, x i ^ 2) = ‖WithLp.toLp 2 x‖ ^ 2 from coordinate_square_euclidean x]
    rw [← Real.rpow_natCast_mul (norm_nonneg _) 2]
    congr 1
    norm_num; ring
  rw [he]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp [Real.zero_rpow (show p/2 ≠ 0 by linarith)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (Real.rpow_add_le_add_rpow (sq_nonneg _) (Finset.sum_nonneg
      (fun i _ => sq_nonneg (x i))) (by linarith) (by linarith)).trans (add_le_add ?_ ih)
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _) 2]
    norm_num
    rw [show 2 * (p/2) = p by ring]

theorem small_vector {d : ℕ} (F : Filtration ℕ mΩ) (X : ℕ → Ω → Vec d)
    (hX : ∀ n, Measurable[F (n+1)] (X n)) (hI : ∀ n, Integrable (X n) μ)
    (hm : ∀ n, μ[X n | F n] =ᵐ[μ] fun _ => 0)
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) :
    positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ,
      ENNReal.ofReal (‖WithLp.toLp 2 (differenceSum X n ω)‖ ^ p)) ≤ᵐ[μ]
      fun ω => (d : ℝ≥0∞) * (ENNReal.ofReal (smallConstant p) * ∑' j : ℕ,
        positiveConditionalMoment (F 0) μ
          (fun x => ENNReal.ofReal (‖WithLp.toLp 2 (X j x)‖ ^ p)) ω) := by
  let f := differenceSum X
  have hf : Martingale f F μ := difference_martingale F X
    (fun n => (hX n).stronglyMeasurable) hI hm
  let Y : Fin d → Ω → ℝ≥0∞ := fun i ω => ⨆ n : ℕ, ENNReal.ofReal (|f n ω i| ^ p)
  let B : ℕ → Ω → ℝ≥0∞ := fun j => positiveConditionalMoment (F 0) μ
    (fun x => ENNReal.ofReal (‖WithLp.toLp 2 (X j x)‖ ^ p))
  have hc (i : Fin d) : positiveConditionalMoment (F 0) μ (Y i) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (smallConstant p) * ∑' j, B j ω := by
    have hcoord := small_scalar (coordinate_martingale hf i)
      (fun ω => by simp [f, differenceSum]) p hp hp2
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
    exact h1.trans (mul_le_mul_left' (ENNReal.tsum_le_tsum h2) _)
  have hfm (n : ℕ) := (hf.stronglyMeasurable n).measurable.mono (F.le n) le_rfl
  have hY (i : Fin d) : Measurable (Y i) := Measurable.iSup fun n =>
    ((continuous_abs.measurable.comp ((measurable_pi_apply i).comp (hfm n))).pow_const p).ennreal_ofReal
  have hV : Measurable (fun ω => ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2 (f n ω)‖ ^ p)) :=
    Measurable.iSup fun n => ((euclidean_norm_measurable _ (hfm n)).pow_const p).ennreal_ofReal
  have hsum := positive_moment_finset_sum Finset.univ (F 0) μ (F.le 0) Y hY
  have hmono := positive_moment_mono (F 0) μ (F.le 0) _ _ hV
    (Finset.measurable_sum Finset.univ (fun i _ => hY i)) (ae_of_all μ fun ω => by
      apply iSup_le
      intro n
      refine (ENNReal.ofReal_le_ofReal (small_euclidean (f n ω) p hp hp2)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)]
      exact Finset.sum_le_sum fun i _ => le_iSup (fun m => ENNReal.ofReal (|f m ω i| ^ p)) n)
  filter_upwards [hsum, hmono, ae_all_iff.mpr hc] with ω hs hle hbound
  rw [hs] at hle
  have ht := hle.trans (Finset.sum_le_sum (fun i _ => hbound i))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using ht


-- Appendix B, noise part of eq:weightdiff. E j contains both the stopping
-- event and the cutoff by the initially measurable endpoint.
theorem stopped_high {d : ℕ} (F : Filtration ℕ mΩ)
    (E : ℕ → Set Ω) (hE : ∀ j, MeasurableSet[F j] (E j))
    (v : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (hv : ∀ n, Measurable[F n] (v n)) (hw : ∀ n, Measurable[F (n + 1)] (w (n + 1)))
    (u : ℕ → Ω → ℝ) (hu : ∀ n ω, 0 ≤ u n ω)
    (hdom : ∀ n ω, ω ∈ E n → ‖WithLp.toLp 2 (v n ω)‖ ^ 2 ≤ u n ω)
    (a : Ω → ℝ) (ha : Measurable[F 0] a)
    (hbudget : ∀ N ω, ∑ j ∈ Finset.range N, u j ω ≤ a ω)
    (p C₂ Cₛ : ℝ) (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hmean : ∀ n, μ[w (n + 1) | F n] =ᵐ[μ] fun _ => 0)
    (hsecond : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (w (n + 1) ω ^ 2)) ≤ᵐ[μ] fun _ => ENNReal.ofReal C₂)
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w (n + 1) ω| ^ p)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Cₛ) :
    positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ,
      ENNReal.ofReal (‖WithLp.toLp 2 (predictableSum
        (fun j => (E j).indicator (v j)) w n ω)‖ ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (vectorConstant d p C₂ Cₛ * a ω ^ (p / 2)) := by
  refine predictable_random_budget_high_moment F _ w (fun j => (hv j).indicator (hE j))
    hw a ha ?_ p C₂ Cₛ hp hC₂ hCₛ hmean hsecond hhigh
  intro N ω
  refine (Finset.sum_le_sum ?_).trans (hbudget N ω)
  intro j _
  by_cases h : ω ∈ E j
  · rw [Set.indicator_of_mem h]
    exact hdom j ω h
  · simp [Set.indicator_of_notMem h, hu j ω]

end TAC.MartingaleBounds
