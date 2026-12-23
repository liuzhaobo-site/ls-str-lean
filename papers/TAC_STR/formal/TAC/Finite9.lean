import TAC.Moments9
import Paper.StableLocalization
import Paper.ConditionalTrace
namespace TAC.Blocks
open Real GramCov.AuxiliaryScore MeasureTheory ProbabilityTheory Filter Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

-- main.tex 404–410. Remove all integrability assumptions on the known past.
theorem test_finite (F : Filtration ℕ m) (w r : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hw : ∀ i, Measurable[F (i+1)] (w i))
    (hr : ∀ i, Measurable[F 0] (r i)) (hx : Measurable[F 0] X)
    (hm : ∀ i, μ[w i|F i] =ᵐ[μ] fun _ => 0)
    (v : ℝ) (hv0 : 0 < v) (hv : ∀ i, μ[fun ω => w i ω*w i ω | F i] =ᵐ[μ] fun _ => v)
    (N : ℕ) :
    positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal ((X ω + ∑ i ∈ Finset.range N,
      (r i ω + if i = 0 then 0 else w (i-1) ω)*w i ω)^2)) =ᵐ[μ]
      fun ω => ENNReal.ofReal (X ω^2 + v * ∑ i ∈ Finset.range N, (r i ω^2 + if i = 0 then 0 else v)) := by
  let D := fun ω => |X ω| + ∑ i ∈ Finset.range N, |r i ω|
  let E := fun k : ℕ => {ω | D ω ≤ (k:ℝ)}
  have he (k) : MeasurableSet[F 0] (E k) := measurableSet_le
    ((continuous_abs.measurable.comp hx).add
      (Finset.measurable_sum _ fun i _ => continuous_abs.measurable.comp (hr i))) measurable_const
  let S := fun (a : Ω → ℝ) (b : ℕ → Ω → ℝ) ω => a ω + ∑ i ∈ Finset.range N,
    (b i ω + if i = 0 then 0 else w (i-1) ω)*w i ω
  have hw2 := GramCov.innovation_memLp_of_positive_variance μ F w v hv0
    (fun i => (hw i).stronglyMeasurable) hv
  have sm (a b) (ha : Measurable[F 0] a) (hb : ∀ i, Measurable[F 0] (b i)) :
      Measurable (S a b) := by
    apply Measurable.add (ha.mono (F.le _) le_rfl)
    apply Finset.measurable_sum
    intro i _
    apply Measurable.mul _ ((hw i).mono (F.le _) le_rfl)
    apply Measurable.add ((hb i).mono (F.le _) le_rfl)
    by_cases hi : i = 0
    · simp [hi]
    · simpa [hi] using ((hw (i-1)).mono (F.le _) le_rfl)
  have H (k : ℕ) : ∀ᵐ ω ∂μ, ω ∈ E k →
      positiveConditionalMoment (F 0) μ (fun x => ENNReal.ofReal ((S X r x)^2)) ω =
      ENNReal.ofReal (X ω^2 + v * ∑ i ∈ Finset.range N, (r i ω^2 + if i = 0 then 0 else v)) := by
    let a := (E k).indicator X
    let b := fun i => if i < N then (E k).indicator (r i) else (fun _ => (0:ℝ))
    have ha : Measurable[F 0] a := hx.indicator (he k)
    have hb (i) : Measurable[F 0] (b i) := by
      unfold b
      split
      · exact (hr i).indicator (he k)
      · exact measurable_const
    have ha2 : MemLp a 2 μ := by
      refine MemLp.of_bound (ha.mono (F.le 0) le_rfl).aestronglyMeasurable k (ae_of_all μ fun ω => ?_)
      by_cases h : ω ∈ E k
      · simp only [a,Set.indicator_of_mem h,norm_eq_abs]
        exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans h
      · simp [a,h]
    have hb2 (i) : MemLp (b i) 2 μ := by
      refine MemLp.of_bound ((hb i).mono (F.le 0) le_rfl).aestronglyMeasurable k (ae_of_all μ fun ω => ?_)
      by_cases hi : i < N
      · by_cases h : ω ∈ E k
        · simp only [b,if_pos hi,Set.indicator_of_mem h,norm_eq_abs]
          exact (Finset.single_le_sum (fun j _ => abs_nonneg (r j ω)) (Finset.mem_range.mpr hi)).trans
            ((le_add_of_nonneg_left (abs_nonneg (X ω))).trans h)
        · simp [b,hi,h]
      · simp [b,hi]
    have hi : MemLp (S a b) 2 μ := by
      refine ha2.add (memLp_finset_sum _ fun i _ => ?_)
      exact predictable_noise_product_L2 (F i) μ (F.le _) _ _ (by
        apply Measurable.add ((hb i).mono (F.mono (Nat.zero_le i)) le_rfl)
        cases i with
        | zero => simp
        | succ j => simpa using hw j) ((hw i).mono (F.le _) le_rfl)
        (by
          cases i with
          | zero => simpa using hb2 0
          | succ j => simpa [Pi.add_def] using (hb2 (j+1)).add (hw2 j))
        (hw2 i) v (by simpa [pow_two] using hv i)
    have hh (i) (hi : i ∈ Finset.range N) (ω) (h : ω ∈ E k) : b i ω = r i ω := by
      simp [b,Finset.mem_range.mp hi,h]
    have ht := GramCov.StableEstimates.positive_moment_known_piece_congr (F 0) μ (F.le 0) (E k)
      (he k) _ _ ((sm X r hx hr).pow_const 2).ennreal_ofReal ((sm a b ha hb).pow_const 2).ennreal_ofReal
      (by
        intro ω h
        unfold S
        rw [show a ω = X ω from Set.indicator_of_mem h _]
        congr 3
        exact Finset.sum_congr rfl fun i hi => by rw [hh i hi ω h])
    filter_upwards [ht,positive_conditional_ofReal (F 0) (F.le 0) _
      ((sm a b ha hb).pow_const 2) (fun _ => sq_nonneg _) hi.integrable_sq,
      test_square μ F w b a hw hw2 hb hb2 ha ha2 hm v hv N] with ω h1 h2 h3
    intro h
    change μ[fun x => S a b x ^ 2 | F 0] ω = _ at h3
    rw [h1 h,h2,h3,show a ω = X ω from Set.indicator_of_mem h _]
    congr 3
    exact Finset.sum_congr rfl fun i hi => by rw [hh i hi ω h]
  filter_upwards [ae_all_iff.mpr H] with ω h
  obtain ⟨k,hk⟩ := exists_nat_ge (D ω)
  exact h k hk
end TAC.Blocks
