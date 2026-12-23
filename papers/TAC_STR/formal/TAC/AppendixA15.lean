import TAC.HighVector12
import TAC.Clip12
universe u
section
open Real MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology

namespace TAC.MartingaleBounds

-- main.tex 675–684, A.1. K precedes the probability space.
theorem fixedscore_uniform (d : ℕ) (p : ℝ) (hp : 1 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (X : ℕ → Ω → Vec d),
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
    intro Ω mΩ μ inst F X hX hI hm
    filter_upwards [small_vector F X hX hI hm p hp h] with ω hw
    simpa only [min_eq_left h, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ hr, mul_assoc]
      using ENNReal.rpow_le_rpow hw hr
  · let A := ENNReal.ofReal ((d : ℝ) ^ (p/2-1))
    refine ⟨(A * ((d : ℝ≥0∞) * ENNReal.ofReal (highConstant p))) ^ (1/p),
      ENNReal.rpow_ne_top_of_nonneg hr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)),?_⟩
    intro Ω mΩ μ inst F X hX hI hm
    filter_upwards [high_vector_of_scalar F X hX hI hm p h (highConstant p) (fun hf h0 => high_scalar hf h0 p h)] with ω hw
    simpa only [min_eq_right h.le, ENNReal.mul_rpow_of_nonneg _ _ hr, ← ENNReal.rpow_mul,
      show 1/p*2=2/p by ring, show p/2*(1/p)=1/2 by field_simp, mul_assoc, A]
      using ENNReal.rpow_le_rpow hw hr
end TAC.MartingaleBounds
end

open MeasureTheory Matrix GramCov GramCov.SourceWeak GramCov.LiteratureMatrixStopping
open scoped ProbabilityTheory MatrixOrder BigOperators GramCov Matrix.Norms.Operator
namespace TAC.Delayed
open GramCov.RLS Real ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1200000
-- main.tex 686–706, A.2. c precedes the filtration and lag.
theorem gramtail_uniform (p K : ℝ) (hp : 1 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) {d : ℕ} (hd : 0 < d) (h : ℕ) (hh : 0 < h),
    ∀ X : ℕ → Ω → Mat d, (∀ i, Measurable[F i] (X i)) →
    (∀ i ω, 0 ≤ X i ω) →
    (∀ i ≥ h, ∀ v : Vec d, ∀ᵐ ω ∂μ, direction (law μ (F (i-h)) (X i) ω) v p K) →
    (fun _ => (7:ℝ)/8) ≤ᵐ[μ]
    μ[({ω | ∀ N, c • (∑ i ∈ Finset.Ico h N, clip (mean (law μ (F (i-h)) (X i) ω) id))
      - (∑ i ∈ Finset.Ico h N, X i ω) ≤
      ((h:ℝ)*matrixLowerRadius d ((1/8)/h)) • (1:Mat d)}.indicator (fun _ => (1:ℝ))) | F 0] := by
  let B := (1+|4*K|)^((p-1)⁻¹)
  have hb : 0 < B := by unfold B; positivity
  have hk : 4*K ≤ B^(p-1) := by
    unfold B
    rw [Real.rpow_inv_rpow (by positivity) (by linarith)]
    linarith [le_abs_self (4*K)]
  have hex : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨(1-Real.exp (-1))*(8*B)⁻¹,by positivity,?_⟩
  intro Ω mΩ μ inst F d hd h hh X hx hn hq
  have hm (i : ℕ) := (hx i).mono (F.le i) le_rfl
  rw [show (7:ℝ)/8 = 1 - 1/8 by norm_num]
  refine delayed_comparison μ F hd h hh X
    (fun i ω => clip (mean (law μ (F (i-h)) (X i) ω) id))
    (fun i ω => clip (X i ω)) hm
    (fun i => clip_measurable _ (mean_measurable _ μ (F.le _) _))
    (fun i => (clip_measurable (mΩ := F i) _ (hx i)).stronglyMeasurable)
    (fun i ω => (clip_bounds _ (hn i ω)).1)
    (fun i ω => (clip_bounds _ (hn i ω)).2.1)
    (fun i ω => (clip_bounds _ (hn i ω)).2.2) (8*B)⁻¹ ?_ _ (by norm_num)
  intro i hi
  filter_upwards [law_psd _ μ (F.le (i-h)) _ (hm i) (hn i),
    law_clip _ μ (F.le (i-h)) _ (hm i) (hn i),
    ae_all_iff.mpr fun j : Fin d => hq i hi (Pi.single j 1),
    ae_all_iff.mpr fun q : Fin d → ℚ => hq i hi (fun j => q j)] with ω h0 hc hj hr
  rw [hc]
  apply law_order _ h0 p K B hp hb hk _ hr
  intro j
  simpa using (hj j).1

end
end TAC.Delayed
