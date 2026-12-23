import LegacyPaper002.DifferenceMoment

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
namespace Paper002.Moment

theorem moment_max {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) :
    (∀ {d : ℕ} (v : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (hv : ∀ n, Measurable[F n] (v n)) (hw : ∀ n, Measurable[F (n + 1)] (w (n + 1)))
    (a : Ω → ℝ) (ha : Measurable[F 0] a)
    (hbudget : ∀ N ω, ∑ j ∈ Finset.range N, ‖WithLp.toLp 2 (v j ω)‖ ^ 2 ≤ a ω)
    (p C₂ Cₛ : ℝ) (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hmean : ∀ n, μ[w (n + 1) | F n] =ᵐ[μ] fun _ => 0)
    (hsecond : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (w (n + 1) ω ^ 2)) ≤ᵐ[μ] fun _ => ENNReal.ofReal C₂)
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w (n + 1) ω| ^ p)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Cₛ),
    positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ,
      ENNReal.ofReal (‖WithLp.toLp 2 (predictableSum v w n ω)‖ ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (vectorConstant d p C₂ Cₛ * a ω ^ (p / 2))) ∧
    (∀ {d : ℕ} (X : ℕ → Ω → Vec d)
    (hX : ∀ n, Measurable[F (n + 1)] (X n)) (hI : ∀ n, Integrable (X n) μ)
    (hmean : ∀ n, μ[X n | F n] =ᵐ[μ] fun _ => 0)
    (a : Ω → ℝ) (ha : Measurable[F 0] a)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Measurable[F n] (b n)) (hb0 : ∀ n ω, 0 ≤ b n ω)
    (hbudget : ∀ N ω, ∑ n ∈ Finset.range N, b n ω ≤ a ω)
    (p C₂ Cₛ : ℝ) (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hsecond : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (‖WithLp.toLp 2 (X n ω)‖ ^ 2)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (C₂ * b n ω))
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (‖WithLp.toLp 2 (X n ω)‖ ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (Cₛ * b n ω ^ (p / 2))),
    positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ,
      ENNReal.ofReal (‖WithLp.toLp 2 (differenceSum X n ω)‖ ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (vectorConstant d p C₂ Cₛ * a ω ^ (p / 2))) ∧
    (∀ (D : ℕ → Ω → ℝ)
    (hD : ∀ n, Measurable[F (n + 1)] (D n)) (hI : ∀ n, Integrable (D n) μ)
    (hmean : ∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0)
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (N : ℕ),
    positiveConditionalMoment (F 0) μ
      (fun ω => ENNReal.ofReal ((Doob.runMax (fun n ω => |differenceSum D n ω|) N ω) ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (smallConstant p) * ∑ j ∈ Finset.range N,
        positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|D j ω| ^ p)) ω) := by
  constructor
  · intro d
    exact predictable_random_budget_high_moment F
  constructor
  · intro d
    exact vector_difference_high_moment F
  · exact small_difference_maximal F

end Paper002.Moment
