import TAC.Arx
import TAC.Martingale
import LegacyPaper002.FirStoppedScore
namespace TAC
open MeasureTheory Paper002 Paper002.Moment
open scoped ProbabilityTheory ENNReal
-- main.tex 332–339. X denotes the normalized stopped differences.
theorem arx_budget_event {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ) (X : ℕ → Ω → Vec d)
    (hX : ∀ n, Measurable[F (n+1)] (X n)) (hI : ∀ n, Integrable (X n) μ)
    (hm : ∀ n, μ[X n | F n] =ᵐ[μ] fun _ => 0)
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (δ : ℝ) (hδ : 0 < δ)
    (hb : ∀ᵐ ω ∂μ, (d : ℝ≥0∞) * (ENNReal.ofReal (smallConstant p) * ∑' j : ℕ,
        positiveConditionalMoment (F 0) μ
          (fun x => ENNReal.ofReal (‖WithLp.toLp 2 (X j x)‖ ^ p)) ω) ≤
          ENNReal.ofReal ((δ^3/2)^p/24)) :
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ 1/24) ∧
      ∀ ω ∉ E, ∀ D : ℕ → ℝ, Monotone D → 0 ≤ D 0 → ∀ n,
      ‖∑ i ∈ Finset.range n, D (i+1) • WithLp.toLp 2 (X i ω)‖ ≤ δ^3 * D n := by
  have hs (n : ℕ) : Measurable (differenceSum X n) :=
    Finset.measurable_fun_sum _ fun i _ => (hX i).mono (F.le _) le_rfl
  have hpos : 0 < δ^3/2 := by positivity
  have ha := FirStoppedScore.conditional_process_maximal_markov (F 0) μ (F.le 0)
    (differenceSum X) hs p (δ^3/2) ((δ^3/2)^p/24) (by linarith) hpos (by positivity)
    ((MartingaleBounds.small_vector F X hX hI hm p hp hp2).trans hb)
  refine ⟨{ω | ∃ n, δ^3/2 ≤ ‖WithLp.toLp 2 (differenceSum X n ω)‖},?_,?_,?_⟩
  · simp only [Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_le measurable_const (euclidean_norm_measurable _ (hs n))
  · filter_upwards [ha] with ω h
    refine h.trans (le_of_eq ?_)
    have ht : 0 < (δ^3/2)^p := by positivity
    rw [div_eq_iff ht.ne']
    ring
  · intro ω hw D hd h0 n
    have hu (j : ℕ) (_ : j ≤ n) : ‖WithLp.toLp 2 (differenceSum X j ω)‖ ≤ δ^3/2 :=
      le_of_not_ge fun h => hw ⟨j,h⟩
    have hx := Arx.predictable_abel (fun j => WithLp.toLp 2 (differenceSum X j ω)) D n
      (δ^3/2) (by simp [differenceSum]) hd h0 hu
    simpa only [← WithLp.toLp_sub,difference_sum_increment,show 2*(δ^3/2) = δ^3 by ring] using hx
end TAC
