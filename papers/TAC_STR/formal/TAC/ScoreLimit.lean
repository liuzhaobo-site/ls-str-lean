import Paper.SourceMatrixRows
import TAC.ScoreNew
namespace TAC
open GramCov Paper002 Paper002.Moment Matrix MeasureTheory Filter
open scoped MatrixOrder ProbabilityTheory ENNReal
set_option maxHeartbeats 1500000

-- main.tex 358–376. The finite-horizon exceptions may be unrelated.
theorem uniform_exception {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (C : ℝ) (hc : 0 ≤ C) (P : Ω → ℕ → Prop)
    (hp : ∀ T : ℕ, ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ C) ∧
      ∀ ω ∉ E, ∀ t ≤ T, P ω t) :
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ C) ∧
      ∀ ω ∉ E, ∀ t, P ω t := by
  choose E hm hb he using hp
  let U := fun i => ⋂ j ≥ i, E j
  have hu (i) : MeasurableSet (U i) := MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hm j
  have hd : Monotone U := fun i j hij ω hx => Set.mem_iInter.mpr fun k =>
    Set.mem_iInter.mpr fun hk => Set.mem_iInter.mp (Set.mem_iInter.mp hx k) (hij.trans hk)
  refine ⟨⋃ i, U i, MeasurableSet.iUnion hu,
    matrixmax_conditional_increasing_union (F 0) μ (F.le _) U hu hd C hc ?_,?_⟩
  · intro i
    refine EventuallyLE.trans (condExp_mono ((integrable_const _).indicator (hu i))
      ((integrable_const _).indicator (hm i)) ?_) (hb i)
    filter_upwards with ω
    by_cases h : ω ∈ U i
    · have hi : ω ∈ E i := Set.mem_iInter.mp (Set.mem_iInter.mp h i) le_rfl
      simp [h,hi]
    · simp [h,Set.indicator_nonneg]
  · intro ω h t
    by_contra hn
    exact h (Set.mem_iUnion.mpr ⟨t,Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun hj =>
      Classical.byContradiction fun hx => hn (he j ω hx t hj)⟩)

-- main.tex 358–376. All times on the same event.
theorem score_all {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {d : ℕ} (F : Filtration ℕ mΩ) (B : ℕ → Ω → Mat d)
    (hBm : ∀ t,Measurable[F 0] (B t)) (hB : ∀ t ω,(B t ω).PosDef)
    (hmono : ∀ ω,Monotone (fun t => B t ω))
    (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1)))
    (K s C₂ Cₛ ε L : ℝ)
    (hK : 0≤K) (hs : 2<s) (hC₂ : 0≤C₂) (hCₛ : 0≤Cₛ) (hε : 0<ε) (hL : 1≤L)
    (hbudget : ∀ t ω,(∑ j ∈ Finset.range t, vecMulVec (v j ω) (v j ω))≤K • B t ω)
    (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
    (hsecond : ∀ j,positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (w (j+1) ω^2))≤ᵐ[μ] fun _ => ENNReal.ofReal C₂)
    (hhigh : ∀ j,positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cₛ)
    (C : ℝ) (hC : 0 ≤ C) (hCL : C ≤ L)
    (hLbound : ∀ ω,L • (1:Mat d)≤B 0 ω)
    (hupper : ∀ t ω,B t ω≤B 0 ω+(C*(t:ℝ)) • (1:Mat d))
    :
    let V := vectorConstant d s C₂ Cₛ * (d:ℝ)^(s/2)
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤
        |V*2^(s/2)/ε^s*K^(s/2)| *((1+1/(s/2-1))*L^(1-s/2))) ∧
      ∀ ω ∉ E, ∀ t,
        ‖WithLp.toLp 2 (inverseSqrt (B t ω) *ᵥ predictableSum v w t ω)‖ ≤
          ε*Real.sqrt (2*(1+d/Real.log 2))*Real.sqrt ⌊L+Real.log (1+(t:ℝ))⌋₊ := by
  intro V
  apply uniform_exception μ F
  · have hp : 0 < s/2-1 := by linarith
    have hl : 0 < L := by linarith
    positivity
  · exact score_clock μ F B hBm hB hmono v hv w hw K s C₂ Cₛ ε L hK hs hC₂ hCₛ
      hε hL hbudget hmean hsecond hhigh C hC hCL hLbound hupper


open GramCov.Nonexit
-- main.tex 358–376. Retain the original score until the first failed Gram test.
theorem score_before {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {d : ℕ} (F : Filtration ℕ mΩ) (B : ℕ → Ω → Mat d)
    (hBm : ∀ t,Measurable[F 0] (B t)) (hB : ∀ t ω,(B t ω).PosDef)
    (hmono : ∀ ω,Monotone (fun t => B t ω))
    (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1)))
    (K s C₂ Cₛ ε L : ℝ)
    (hK : 0≤K) (hs : 2<s) (hC₂ : 0≤C₂) (hCₛ : 0≤Cₛ) (hε : 0<ε) (hL : 1≤L)
    (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
    (hsecond : ∀ j,positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (w (j+1) ω^2))≤ᵐ[μ] fun _ => ENNReal.ofReal C₂)
    (hhigh : ∀ j,positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cₛ)
    (C : ℝ) (hC : 0 ≤ C) (hCL : C ≤ L)
    (hLbound : ∀ ω,L • (1:Mat d)≤B 0 ω)
    (hupper : ∀ t ω,B t ω≤B 0 ω+(C*(t:ℝ)) • (1:Mat d))
    :
    let V := vectorConstant d s C₂ Cₛ * (d:ℝ)^(s/2)
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤
        |V*2^(s/2)/ε^s*K^(s/2)| *((1+1/(s/2-1))*L^(1-s/2))) ∧
      ∀ ω ∉ E, ∀ t,
        (∀ j < t, (∑ i ∈ Finset.range (j+1), vecMulVec (v i ω) (v i ω)) ≤ K • B (j+1) ω) →
        ‖WithLp.toLp 2 (inverseSqrt (B t ω) *ᵥ predictableSum v w t ω)‖ ≤
          ε*Real.sqrt (2*(1+d/Real.log 2))*Real.sqrt ⌊L+Real.log (1+(t:ℝ))⌋₊ := by

  intro V
  let keep := fun (_ : ℕ) (_ : Ω) => True
  let u := testedRow v B K keep
  have hu := tested_row_predictable F v B K keep hv hBm (fun _ => by simp [keep])
  have hb (n : ℕ) (ω : Ω) :
      (∑ j ∈ Finset.range n, vecMulVec (u j ω) (u j ω)) ≤ K • B n ω := by
    unfold u
    rw [← tested_gram_sum]
    exact tested_gram_budget v B K hK keep (fun ω => (hB 0 ω).posSemidef) hmono n ω
  obtain ⟨E,he,hp,ha⟩ := score_all μ F B hBm hB hmono u hu w hw K s C₂ Cₛ ε L hK hs hC₂ hCₛ
    hε hL hb hmean hsecond hhigh C hC hCL hLbound hupper
  refine ⟨E,he,hp,fun ω hω t ht => ?_⟩
  have heq : predictableSum u w t ω = predictableSum v w t ω :=
    Finset.sum_congr rfl fun j hj => congrArg (fun x => w (j+1) ω • x)
      (tested_rows_agree_before v B K keep ω t (fun _ _ => trivial) ht j (Finset.mem_range.mp hj))
  rw [← heq]
  exact ha ω hω t
end TAC
