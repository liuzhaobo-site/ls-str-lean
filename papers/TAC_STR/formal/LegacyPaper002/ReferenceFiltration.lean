import LegacyPaper002.NoiseGrowth
import LegacyPaper002.ClassicalLS

set_option autoImplicit false

namespace Paper002

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory

noncomputable def fullReferenceFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (reference innovation : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (reference j)) (hw : ∀ j, Measurable (innovation j)) :
    Filtration ℕ mΩ where
  seq n := (⨆ j, MeasurableSpace.comap (reference j) (borel ℝ)) ⊔
    ⨆ j, ⨆ (_ : j < n), MeasurableSpace.comap (innovation j) (borel ℝ)
  mono' := by
    intro n k hnk
    apply sup_le_sup le_rfl
    refine iSup₂_le fun j hj => ?_
    exact le_iSup₂_of_le j (lt_of_lt_of_le hj hnk) le_rfl
  le' := by
    intro n
    apply sup_le
    · exact iSup_le fun j => (hr j).comap_le
    · exact iSup₂_le fun j _ => (hw j).comap_le

noncomputable def physicalNoise {Ω : Type*} (innovation : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n + 1 => innovation n

theorem full_reference_initial {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (reference innovation : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (reference j)) (hw : ∀ j, Measurable (innovation j)) :
    fullReferenceFiltration reference innovation hr hw 0 =
      ⨆ j, MeasurableSpace.comap (reference j) (borel ℝ) := by
  change _ ⊔ (⨆ j, ⨆ (_ : j < 0), _) = _
  simp

theorem full_reference_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (reference innovation : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (reference j)) (hw : ∀ j, Measurable (innovation j))
    (j n : ℕ) : Measurable[fullReferenceFiltration reference innovation hr hw n] (reference j) := by
  apply Measurable.of_comap_le
  exact (le_iSup (fun k => MeasurableSpace.comap (reference k) (borel ℝ)) j).trans le_sup_left

theorem full_reference_innovation_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (reference innovation : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (reference j)) (hw : ∀ j, Measurable (innovation j))
    (n : ℕ) : Measurable[fullReferenceFiltration reference innovation hr hw (n + 1)] (innovation n) := by
  apply Measurable.of_comap_le
  exact le_sup_of_le_right (le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl)

theorem physical_noise_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (reference innovation : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (reference j)) (hw : ∀ j, Measurable (innovation j))
    (n : ℕ) : Measurable[fullReferenceFiltration reference innovation hr hw n] (physicalNoise innovation n) := by
  cases n with
  | zero => exact measurable_const
  | succ n => exact full_reference_innovation_measurable reference innovation hr hw n

theorem full_reference_noise_growth {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (reference innovation : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (reference j)) (hw : ∀ j, Measurable (innovation j))
    (ν γ : ℝ) (hν : 2 < ν) (hγ : 2 / ν < γ)
    (hmoment : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      positiveConditionalMoment (fullReferenceFiltration reference innovation hr hw n) μ
        (fun x => ENNReal.ofReal (|innovation n x| ^ ν)) ω ≤ ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, physicalNoise innovation n ω ^ 2 ≤ (n : ℝ) ^ γ := by
  exact noise_eventually_square_bound μ (fullReferenceFiltration reference innovation hr hw)
    (physicalNoise innovation) (physical_noise_adapted reference innovation hr hw) ν γ hν hγ hmoment

theorem noise_growth_random_endpoints {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (w : ℕ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (γ : ℝ)
    (hnoise : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, w n ω ^ 2 ≤ (n : ℝ) ^ γ)
    (hτ : ∀ᵐ ω ∂μ, Tendsto (fun k => τ k ω) atTop atTop) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, w (τ k ω) ω ^ 2 ≤ (τ k ω : ℝ) ^ γ := by
  filter_upwards [hnoise, hτ] with ω hn ht
  exact ht.eventually hn

theorem gain_separation_random_endpoints {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (r gainError : ℕ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (η : ℝ) (hη : 0 < η)
    (hr : ∀ᵐ ω ∂μ, Tendsto (fun n => r n ω) atTop atTop)
    (hτ : ∀ᵐ ω ∂μ, Tendsto (fun k => τ k ω) atTop atTop)
    (hgain : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, η ≤ |gainError (τ k ω) ω|) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => Real.sqrt (Real.log (r (τ k ω) ω)) * |gainError (τ k ω) ω|) atTop atTop := by
  filter_upwards [hr, hτ, hgain] with ω hR ht hg
  exact separated_gain_condition (fun k => r (τ k ω) ω) (fun k => gainError (τ k ω) ω)
    atTop η hη (hR.comp ht) hg

end Paper002
