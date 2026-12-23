import Paper.NoiseSquareLaw
import Paper.MainAssembly

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal ProbabilityTheory Topology BigOperators

-- latex/main.tex:144-180,350-365. The physical local recovery estimate remains explicit.
theorem closed_optimality_from_noise_conditions_and_local_success
    {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Countable I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : Ω → ClosedState p q)
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j))
    (hs₀ : Measurable[fullReferenceFiltration r w hr hw 0] s₀)
    (D : I → Set Ω)
    (hD : ∀ i, MeasurableSet[⨆ n, fullReferenceFiltration r w hr hw n] (D i))
    (hcover : ∀ᵐ ω ∂μ, ∃ i, ω ∈ D i)
    (S : I → ℕ → Set Ω) (hS : ∀ i n, MeasurableSet (S i n))
    (hdisjoint : ∀ i n, ∀ᵐ ω ∂μ,
      ω ∈ closedRandomTrackingFailure p q truth s₀ r w ∩ D i → ω ∉ S i n)
    (hlocal : ∀ i, ∀ᵐ ω ∂μ,
      ω ∈ closedRandomTrackingFailure p q truth s₀ r w ∩ D i →
      ∃ times : ℕ → ℕ, Tendsto times atTop atTop ∧ ∀ᶠ k in atTop,
        (9/32:ℝ) ≤ μ[(S i (times k)).indicator (fun _ => (1:ℝ)) |
          fullReferenceFiltration r w hr hw (times k)] ω)
    (v ν : ℝ) (hv : 0 < v) (hν : 2 < ν)
    (hvariance : ∀ n, μ[(fun ω => w n ω^2) |
      fullReferenceFiltration r w hr hw n] =ᵐ[μ] fun _ => v)
    (c : ℕ → Ω → ℝ≥0∞)
    (hc : ∀ n, Measurable[fullReferenceFiltration r w hr hw n] (c n))
    (hconditional : ∀ n A, MeasurableSet[fullReferenceFiltration r w hr hw n] A →
      (∫⁻ ω in A, ENNReal.ofReal (|w n ω|^ν) ∂μ) ≤ ∫⁻ ω in A, c n ω ∂μ)
    (hbounded : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n, c n ω ≤ ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ,
      ((fun N => ∑ j ∈ Finset.range N,
        closedResidual p q truth (s₀ ω) (fun k => r k ω) (fun k => w k ω) j^2)
        =o[atTop] (fun N => (N:ℝ))) ∧
      Tendsto (fun N => (∑ j ∈ Finset.range N,
        ((closedRun p q truth (s₀ ω) (fun k => r k ω) (fun k => w k ω) (j+1)).2.1 0-r j ω)^2)
        /(N:ℝ)) atTop (𝓝 v) := by
  have hphysical := NoiseSquare.paper_noise_square_strong_law r w hr hw v ν hv hν
    hvariance c hc hconditional hbounded
  have hW : ∀ᵐ ω ∂μ, Tendsto
      (fun N => (∑ j ∈ Finset.range N, w j ω^2)/(N:ℝ)) atTop (𝓝 v) := by
    simpa only [physicalNoise] using hphysical
  exact closed_optimality_from_local_success μ (fullReferenceFiltration r w hr hw)
    p q truth s₀ hs₀ r w (fun j => full_reference_measurable r w hr hw j 0)
    (full_reference_innovation_measurable r w hr hw) D hD hcover S hS hdisjoint hlocal v hW

end GramCov
