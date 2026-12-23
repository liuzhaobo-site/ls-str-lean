import TAC.Main9
import TAC.Envelope10
namespace TAC
open MeasureTheory Paper002 Paper002.Moment GramCov.NoiseSquare Filter
open scoped ENNReal ProbabilityTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (F : Filtration ℕ m)
-- main.tex 262, 358–376. Mask only the current innovation.
theorem mask11 (w : ℕ → Ω → ℝ) (hw : ∀ n, Measurable[F (n+1)] (w n))
    (σ ν K : ℝ) (hs : 2<ν) (hmean : ∀ i, μ[w i | F i] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ n, positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) :
    let c := fun n => positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (|w n ω|^ν))
    let z := fun n => {x | c n x ≤ ENNReal.ofReal K}.indicator (fun x => w n x)
    (∀ n, Measurable[F (n+1)] (z n)) ∧ (∀ n, μ[z n | F n] =ᵐ[μ] fun _ => 0) ∧
    (∀ n, positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (z n x^2))
      ≤ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) ∧
    (∀ n, positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|z n x|^ν)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal K) := by
  intro c z
  have hg (n) := (hw n).mono (F.le _) le_rfl
  have hi (n) := (GenuineNoise.genuine_variance_integrable μ F (w n) (hg n) n σ (hvar n)).1
  have hc (n) : Measurable[F n] (c n) := positive_moment_measurable _ _ _
  let U := fun n => {x | c n x ≤ ENNReal.ofReal K}
  have hu (n) : MeasurableSet[F n] (U n) := measurableSet_le (hc n) measurable_const
  have hz (n) : Measurable[F (n+1)] (z n) :=
    (hw n).indicator (F.mono (Nat.le_succ n) _ (hu n))
  refine ⟨hz,?_,?_,?_⟩
  · intro n
    filter_upwards [condExp_indicator (hi n) (hu n),hmean n]
      with ω h h'
    refine h.trans ?_
    by_cases ha : ω ∈ U n
    · rw [Set.indicator_of_mem ha]; exact h'
    · rw [Set.indicator_of_notMem ha]
  · intro n
    refine (positive_moment_mono (F n) μ (F.le _) _ _ ((((hz n).mono (F.le _) le_rfl).pow_const 2).ennreal_ofReal)
      (((hg n).pow_const 2).ennreal_ofReal) ?_).trans (hvar n).le
    filter_upwards with x
    change ENNReal.ofReal ((U n).indicator (w n) x ^2) ≤ _
    by_cases a : x ∈ U n <;> simp [a]
  · intro n
    apply positive_moment_le_of_integrals (F n) μ (F.le n) _ _
      (((continuous_abs.measurable.comp ((hz n).mono (F.le _) le_rfl)).pow_const ν).ennreal_ofReal)
      measurable_const
    intro S hS
    have he : (fun x => ENNReal.ofReal (|z n x|^ν)) =
        (U n).indicator (fun x => ENNReal.ofReal (|w n x|^ν)) := by
      funext x
      change ENNReal.ofReal (|(U n).indicator (fun x => w n x) x|^ν) = _
      by_cases ha : x ∈ U n
      · rw [Set.indicator_of_mem ha,Set.indicator_of_mem ha]
      · rw [Set.indicator_of_notMem ha,Set.indicator_of_notMem ha,abs_zero,
          Real.zero_rpow (by linarith : ν ≠ 0),ENNReal.ofReal_zero]
    simp only [Function.comp_apply]
    rw [he,lintegral_indicator (F.le n _ (hu n)),Measure.restrict_restrict (F.le n _ (hu n)),Set.inter_comm]
    rw [← positive_moment_set_integral (F n) μ (F.le n) (fun x => ENNReal.ofReal (|w n x|^ν))
        (((continuous_abs.measurable.comp (hg n)).pow_const ν).ennreal_ofReal) _ (hS.inter (hu n))]
    refine le_trans ?_ (lintegral_mono_set (Set.inter_subset_left : S ∩ U n ⊆ S))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (F.le n _ (hS.inter (hu n)))] with x hx
    exact hx.2
open GramCov Matrix
open scoped MatrixOrder Topology
set_option maxHeartbeats 2400000
-- main.tex 358–376. Apply the prefix test on the original filtration, at any restart.
theorem restart_score11 (w : ℕ → Ω → ℝ) {d : ℕ} (hw : ∀ j, Measurable[F (j+1)] (w j))
    (σ ν K δ : ℝ) (hs : 2<ν) (hk : 0 ≤ K) (hd : 0 < δ) (k : ℕ)
    (hm : ∀ i, μ[w i | F i] =ᵐ[μ] fun _ => 0)
    (hv : ∀ i, positiveConditionalMoment (F i) μ (fun x => ENNReal.ofReal (w i x^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (n : ℕ) (L : ℝ), H ≤ L →
    ∀ (B : ℕ → Ω → Mat d) (v : ℕ → Ω → Vec d),
    (∀ t, Measurable[F n] (B t)) → (∀ t x, (B t x).PosDef) →
    (∀ x, Monotone (fun t => B t x)) → (∀ j, Measurable[F (n+j)] (v j)) →
    (∀ x, L • (1:Mat d) ≤ B 0 x) →
    (∀ t x, B t x ≤ B 0 x + (L*(t:ℝ)) • (1:Mat d)) →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ x ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F n] x ≤ 1/16) ∧
      ∀ x ∉ E, x ∈ momentLocalization μ F w ν k → ∀ t,
        (∀ j < t, (∑ i ∈ Finset.range (j+1), vecMulVec (v i x) (v i x)) ≤ K • B (j+1) x) →
        ‖WithLp.toLp 2 (inverseSqrt (B t x) *ᵥ (∑ i ∈ Finset.range t, w (n+i) x • v i x))‖ ≤
          δ^2/4*Real.sqrt (clock9 L t) := by
  let R := Real.sqrt (2*(1+(d:ℝ)/Real.log 2))
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hr : 0 < R := by unfold R; positivity
  let ε := δ^2/4/R
  have he : 0 < ε := by unfold ε; positivity
  let V := vectorConstant d ν (σ^2) k * (d:ℝ)^(ν/2)
  let C := |V*2^(ν/2)/ε^ν*K^(ν/2)|
  have ht : Tendsto (fun x : ℝ => C*((1+1/(ν/2-1))*x^(1-ν/2))) atTop (𝓝 0) := by
    simpa [neg_sub] using (((tendsto_rpow_neg_atTop (by linarith : 0 < ν/2-1)).const_mul
      (1+1/(ν/2-1))).const_mul C)
  obtain ⟨H,hH⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16)))
  refine ⟨max 1 H,le_max_left _ _,?_⟩
  intro n L hL B v hB hp hmono hvm hl hu
  let U := fun i => {x | positiveConditionalMoment (F i) μ (fun y => ENNReal.ofReal (|w i y|^ν)) x ≤ ENNReal.ofReal (k:ℝ)}
  let z := fun j => (U (n+(j-1))).indicator (w (n+(j-1)))
  obtain ⟨hz,hmz,hvz,hkz⟩ := mask11 μ F w hw σ ν k hs hm hv
  have hl' := (max_le_iff.mp hL).1
  obtain ⟨E,hE,pe,ee⟩ := score_before μ (restartedFiltration F n) B hB hp hmono v hvm z
    (fun j => hz (n+j)) K ν (σ^2) k ε L hk hs (sq_nonneg _) (Nat.cast_nonneg _) he hl'
    (fun j => hmz (n+j)) (fun j => hvz (n+j)) (fun j => hkz (n+j)) L (by linarith) le_rfl hl hu
  refine ⟨E,hE,?_,?_⟩
  · filter_upwards [pe] with x hx
    exact hx.trans (hH L (max_le_iff.mp hL).2).le
  intro x hx hg t h
  have hz' : predictableSum v z t x = ∑ i ∈ Finset.range t, w (n+i) x • v i x := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun a : ℝ => a • v i x) (Set.indicator_of_mem (show x ∈ U (n+i) from hg _) _)
  have h0 := ee x hx t h
  rw [hz',show ε*R = δ^2/4 from div_mul_cancel₀ _ hr.ne'] at h0
  exact h0
end TAC
