import TAC.Score11
import TAC.Physical11
import Paper.SourceComparisonEvent
namespace TAC
open MeasureTheory Paper002 Paper002.Moment GramCov Filter Matrix Finset
open scoped MatrixOrder ENNReal ProbabilityTheory Topology
set_option maxHeartbeats 2500000
variable {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (F : Filtration ℕ m) (w : ℕ → Ω → ℝ)
-- main.tex 358–376. The upper envelope is needed only on the tested path.
theorem local_score11 {d : ℕ} (hw : ∀ j, Measurable[F (j+1)] (w j))
    (σ ν K δ : ℝ) (hs : 2<ν) (hk : 0 ≤ K) (hd : 0 < δ) (k : ℕ)
    (hm : ∀ i, μ[w i | F i] =ᵐ[μ] fun _ => 0)
    (hv : ∀ i, positiveConditionalMoment (F i) μ (fun x => ENNReal.ofReal (w i x^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (n : ℕ) (L : ℝ), H ≤ L →
    ∀ (B : ℕ → Ω → Mat d) (v : ℕ → Ω → Vec d),
    (∀ t, Measurable[F n] (B t)) → (∀ t x, (B t x).PosDef) →
    (∀ x, Monotone (fun t => B t x)) → (∀ j, Measurable[F (n+j)] (v j)) →
    (∀ x, L • (1:Mat d) ≤ B 0 x) →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ x ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F n] x ≤ 1/16) ∧
      ∀ x ∉ E, x ∈ momentLocalization μ F w ν k →
        (∀ t, B t x ≤ B 0 x + (L*(t:ℝ)) • (1:Mat d)) → ∀ t,
        (∀ j < t, (∑ i ∈ Finset.range (j+1), vecMulVec (v i x) (v i x)) ≤ K • B (j+1) x) →
        ‖WithLp.toLp 2 (inverseSqrt (B t x) *ᵥ (∑ i ∈ Finset.range t, w (n+i) x • v i x))‖ ≤
          δ^2/4*Real.sqrt (clock9 L t) := by
  obtain ⟨H,hH,hh⟩ := restart_score11 μ F w (d:=d) hw σ ν K δ hs hk hd k hm hv
  refine ⟨H,hH,?_⟩
  intro n L hL B v hB hp hmono hvm hl
  let U := {x | ∀ t, B t x ≤ B 0 x + (L*(t:ℝ)) • (1:Mat d)}
  have hu : MeasurableSet[F n] U := by
    letI : MeasurableSpace Ω := F n
    letI : MeasurableAdd₂ (Mat d) := inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
    unfold U
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun t => GramCov.Nonexit.finite_matrix_order_event_measurable _ _
      (hB t) ((hB 0).add measurable_const)
  classical
  let A := fun t => U.piecewise (B t) (B 0)
  have h0 (x) : A 0 x = B 0 x := by simp [A,Set.piecewise]
  have ha (t) : Measurable[F n] (A t) := (hB t).piecewise hu (hB 0)
  have hap (t x) : (A t x).PosDef := by
    by_cases h : x ∈ U <;> simp [A,h,hp]
  have ham (x) : Monotone (fun t => A t x) := by
    intro i j hij
    by_cases h : x ∈ U <;> simp [A,h,hmono x hij]
  have hau (t x) : A t x ≤ A 0 x + (L*(t:ℝ)) • (1:Mat d) := by
    rw [h0]
    by_cases h : x ∈ U
    · simpa [A,h] using h t
    · simp only [A,Set.piecewise,h,if_false]
      exact le_add_of_nonneg_right (Matrix.PosSemidef.one.smul
        (mul_nonneg (by linarith : 0 ≤ L) (Nat.cast_nonneg t))).nonneg
  obtain ⟨E,hE,pe,ee⟩ := hh n L hL A v ha hap ham hvm (fun x => by rw [h0];exact hl x) hau
  refine ⟨E,hE,pe,?_⟩
  intro x hx hg h t
  simpa [A,show x ∈ U from h] using ee x hx hg t
end TAC
