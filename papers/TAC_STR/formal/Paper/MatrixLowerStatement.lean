import Paper.MatrixDeviation

set_option autoImplicit false

namespace GramCov

open Matrix RLS MeasureTheory Filter
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology

noncomputable def matrixLowerRadius (d : ℕ) (η : ℝ) : ℝ := 32 * (d : ℝ) / η

noncomputable def matrixLowerTail (d : ℕ) (R : ℝ) : ℝ :=
  if 0 ≤ R then 32 * (d : ℝ) / (R + 32) else 1

-- Needed by the bounded innovation-block argument in main.tex:454-465.
-- Its proof on probability spaces is supplied by the local stopping argument.
def NormalizedMatrixLowerBound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (d : ℕ) : Prop :=
  ∀ (Z : ℕ → Ω → Mat d),
    (∀ n, StronglyMeasurable[ℱ (n+1)] (Z n)) →
    (∀ n ω, 0 ≤ Z n ω) → (∀ n ω, Z n ω ≤ 1) →
    ∀ R : ℝ, 0 ≤ R →
      μ[({ω | ∃ n, ¬ (1-Real.exp (-1)) •
        (∑ j ∈ Finset.range n, conditionalMatrix (ℱ j) μ (Z j) ω) -
        (∑ j ∈ Finset.range n, Z j ω) ≤ R • (1 : Mat d)}.indicator
          (fun _ => (1 : ℝ))) | ℱ 0] ≤ᵐ[μ]
            fun _ => 32 * (d : ℝ) / (R + 32)

end GramCov
