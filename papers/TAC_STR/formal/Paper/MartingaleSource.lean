import Paper.LSClosed

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov

theorem linear_martingale_tail_source {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p C ε : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : Filtration ℕ mΩ) (D : ℕ → Ω → ℝ),
      (∀ n, Measurable[F (n+1)] (D n)) → (∀ n, Integrable (D n) μ) →
      (∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|D n ω| ^ p))
        ≤ᵐ[μ] fun _ => ENNReal.ofReal C) →
      ∀ R : ℝ, 1 ≤ R →
        μ[({ω | ∃ n : ℕ, ε * n + R < |∑ j ∈ Finset.range n, D j ω|}).indicator
          (fun _ => (1 : ℝ)) | F 0] ≤ᵐ[μ] fun _ => K * R ^ (1-p) := by
  obtain ⟨K, hK, htail⟩ := LinearMartingale.linear_martingale_tail (μ := μ) p (max C 0) ε hp hp2
    (le_max_right _ _) hε
  refine ⟨K, hK, ?_⟩
  intro F D hD hI hm hmom
  exact htail F D hD hI hm (fun n =>
    (hmom n).trans (ae_of_all μ fun _ => ENNReal.ofReal_le_ofReal (le_max_left _ _)))


theorem source_martingale_bounds :
    (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p C ε η : ℝ)
    (hp : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε) (hη : 0 < η),
∃ R : ℝ, 0 ≤ R ∧ ∀ (F : Filtration ℕ mΩ) (u D : ℕ → Ω → ℝ),
      (∀ n, Measurable[F n] (u n)) → (∀ n ω, 0 ≤ u n ω) →
      (∀ n, Measurable[F (n + 1)] (D n)) → (∀ n, Integrable (D n) μ) →
      (∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (|D n ω| ^ p))
        ≤ᵐ[μ] fun ω => ENNReal.ofReal (C * u n ω)) →
      (fun _ => 1 - η) ≤ᵐ[μ]
        μ[({ω | ∀ n : ℕ, |∑ j ∈ Finset.range n, D j ω| ≤
          ε * PredictableClock.clock (fun k => u k ω) n + R}).indicator (fun _ => (1 : ℝ)) | F 0]) ∧
    (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p C ε : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε),
∃ K : ℝ, 0 ≤ K ∧ ∀ (F : Filtration ℕ mΩ) (D : ℕ → Ω → ℝ),
      (∀ n, Measurable[F (n+1)] (D n)) → (∀ n, Integrable (D n) μ) →
      (∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|D n ω| ^ p))
        ≤ᵐ[μ] fun _ => ENNReal.ofReal C) →
      ∀ R : ℝ, 1 ≤ R →
        μ[({ω | ∃ n : ℕ, ε * n + R < |∑ j ∈ Finset.range n, D j ω|}).indicator
          (fun _ => (1 : ℝ)) | F 0] ≤ᵐ[μ] fun _ => K * R ^ (1-p)) ∧
    (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v s K η : ℝ) (hv : 0 < v)
    (hs : 2 < s) (hs4 : s ≤ 4) (hη : 0 < η),
∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ (p q : ℕ) (truth : Vec (p+(q+1))) (F : Filtration ℕ mΩ)
        (s₀ : Ω → ClosedState p q) (r w : ℕ → Ω → ℝ),
      (∀ ω, (s₀ ω).1.2.PosDef) → Measurable[F 0] s₀ →
      (∀ n, Measurable[F 0] (r n)) → (∀ n, Measurable[F (n+1)] (w n)) →
      (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => v) →
      (∀ n, Paper002.positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|w n ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K) →
      (∀ᵐ ω ∂μ, ∀ n, closedGain p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) ≠ 0) →
      let run := fun n ω => closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let φ := fun n ω => closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let e := fun n ω => closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let h := fun n ω => leverage (run n ω).1.2 (φ n ω)
      let V := fun n ω => energy (run n ω).1.2 ((run n ω).1.1 - truth)
      (fun _ => 1 - η) ≤ᵐ[μ]
        μ[({ω | ∀ n : ℕ, V n ω + (∑ j ∈ Finset.range n, e j ω ^ 2 / (1 + h j ω)) ≤
          C * (V 0 ω + R + Real.log ((run n ω).1.2.det / (s₀ ω).1.2.det))}).indicator
          (fun _ => (1 : ℝ)) | F 0]) := by
  exact ⟨@GramCov.PredictableClock.uniform_predictable_clock_probability, @GramCov.linear_martingale_tail_source, @GramCov.source_ls_restart_high_probability⟩

end GramCov
