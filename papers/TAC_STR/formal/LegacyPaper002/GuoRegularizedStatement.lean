import LegacyPaper002.NoiseReplacement

set_option autoImplicit false
namespace Paper002.Moment.GuoGlobal
open Matrix MeasureTheory Filter Asymptotics
open scoped ENNReal ProbabilityTheory
universe u

-- Source: latex/main.tex:257-261. The manuscript uses log(e+r_n),
-- including bounded or zero regressors, and sums the full prefix from zero.
def GuoRegularizedLSBounds : Prop :=
  ∀ (d : ℕ) (Ω : Type u) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (φ : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (truth : Vec d) (σ ν : ℝ), 0 < d → 0 < σ^2 → 2 < ν →
    (∀ n, Measurable[F n] (φ n)) → (∀ n, Measurable[F (n+1)] (w n)) →
    (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
    (∀ n, positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2)) =ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2)) →
    (∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω ≤ ENNReal.ofReal K) →
    ∀ᵐ ω ∂μ,
      let v := fun n => φ n ω
      let e := fun n => estimates (1 : Mat d) v (fun j => v j ⬝ᵥtruth+w j ω) 0 n-truth
      ((fun n => ∑ j ∈ Finset.range n, (v j ⬝ᵥe j)^2 /
        (1+leverage (information 1 v j) (v j))) =O[atTop]
        (fun n => Real.log (Real.exp 1+regressorEnergy v n))) ∧
      ((fun n => energy (information 1 v n) (e n)) =O[atTop]
        (fun n => Real.log (Real.exp 1+regressorEnergy v n)))

end Paper002.Moment.GuoGlobal
