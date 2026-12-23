import Paper.BlockLower
import Paper.DyadicEnergy

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.BlockLower

theorem actual_dyadic_energy_high_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p C c η B : ℝ)
    (hp : 1 < p) (hp2 : p ≤ 2) (hC : 0 ≤ C) (hc : 0 < c) (hη : 0 < η) (hB : 0 ≤ B) :
    ∃ R' : ℝ, 0 ≤ R' ∧ ∀ (F : Filtration ℕ mΩ) (m : MeasurableSpace Ω) (hm : m ≤ F 0),
      letI : MeasurableSpace Ω := mΩ;
      ∀ (e : ℕ → Ω → ℝ) (N : Ω → ℕ) (H : Ω → ℝ),
      (∀ t, Measurable (e t)) → (∀ t ω, 0 ≤ e t ω) → Measurable[m] H →
      (∀ ω, 0 < N ω) → (∀ ω, 0 < H ω) → (∀ ω, (N ω : ℝ) ≤ B * H ω) →
      (∀ j, Measurable[F (j + 1)] (fun ω => blockMass (fun t => e t ω) (N ω) j)) →
      (∀ j, positiveConditionalMoment m μ
        (fun ω => ENNReal.ofReal (|blockMass (fun t => e t ω) (N ω) j| ^ p))
        ≤ᵐ[μ] fun _ => ENNReal.ofReal C) →
      (∀ j, (fun _ => c) ≤ᵐ[μ] μ[(fun ω => blockMass (fun t => e t ω) (N ω) j) | F j]) →
      μ[({ω | ∃ T : ℕ, (∑ t ∈ Finset.range T, e t ω) <
        (c / 2) / Real.log 2 * Real.log (1 + (T : ℝ) / H ω) - R'}).indicator
        (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ] fun _ => η := by
  obtain ⟨R, hR, htail⟩ := positive_drift_initial_high_probability μ p C c η hp hp2 hC hc hη
  let R' := R + c + (c / 2) / Real.log 2 * Real.log (1 + B)
  have hR' : 0 ≤ R' := by
    have hl : 0 ≤ Real.log (1 + B) := Real.log_nonneg (by linarith)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [R']
    positivity
  refine ⟨R', hR', ?_⟩
  intro F m hm
  letI : MeasurableSpace Ω := mΩ
  intro e N H he he0 hH hNpos hHpos hNH hW hmom hdrift
  let W : ℕ → Ω → ℝ := fun j ω => blockMass (fun t => e t ω) (N ω) j
  have ht := htail F m hm W hW hmom hdrift
  let E : Set Ω := {ω | ∃ T : ℕ, (∑ t ∈ Finset.range T, e t ω) <
    (c / 2) / Real.log 2 * Real.log (1 + (T : ℝ) / H ω) - R'}
  let Q : Set Ω := {ω | ∃ n : ℕ, (∑ j ∈ Finset.range n, W j ω) < c / 2 * n - (R + c / 2)}
  have hHH : Measurable H := hH.mono (hm.trans (F.le 0)) le_rfl
  have hE : MeasurableSet E := by
    simp only [E, Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro T
    exact measurableSet_lt (Finset.measurable_sum _ fun t _ => he t)
      ((measurable_const.mul ((measurable_const.add (measurable_const.div hHH)).log)).sub_const R')
  have hQ : MeasurableSet Q := by
    simp only [Q, Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt
      (Finset.measurable_sum _ fun j _ => (hW j).mono (F.le (j + 1)) le_rfl) measurable_const
  have hsub : E ⊆ Q := by
    intro ω hω
    by_contra hq
    have hblocks (n : ℕ) : c / 2 * n - (R + c / 2) ≤ ∑ j ∈ Finset.range n, W j ω :=
      le_of_not_gt (fun hn => hq ⟨n, hn⟩)
    obtain ⟨T, hT⟩ := hω
    have henergy := actual_energy_log_lower (fun t => e t ω) (fun t => he0 t ω)
      (N ω) (hNpos ω) (c / 2) (R + c / 2) (H ω) B (by positivity) (by linarith)
      (hHpos ω) hB (hNH ω) hblocks T
    have hRId : R + c / 2 + c / 2 + c / 2 / Real.log 2 * Real.log (1 + B) = R' := by dsimp [R']; ring
    rw [hRId] at henergy
    exact hT.not_ge henergy
  have hind : E.indicator (fun _ => (1 : ℝ)) ≤ Q.indicator (fun _ => (1 : ℝ)) := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hsub hω)]
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hCE := condExp_mono (μ := μ) (m := m)
    ((integrable_const (1 : ℝ)).indicator hE) ((integrable_const (1 : ℝ)).indicator hQ) (ae_of_all μ hind)
  exact hCE.trans ht

theorem source_dyadic_log_from_block_moments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p C c η C₀ : ℝ)
    (hp : 1 < p) (hp2 : p ≤ 2) (hC : 0 ≤ C) (hc : 0 < c) (hη : 0 < η) (hC₀ : 0 < C₀) :
    ∃ R' : ℝ, 0 ≤ R' ∧ ∀ (F : Filtration ℕ mΩ) (m : MeasurableSpace Ω) (hm : m ≤ F 0),
      letI : MeasurableSpace Ω := mΩ;
      ∀ (e : ℕ → Ω → ℝ) (H : Ω → ℝ),
      (∀ t, Measurable (e t)) → (∀ t ω, 0 ≤ e t ω) → Measurable[m] H → (∀ ω, 1 ≤ H ω) →
      (∀ j, Measurable[F (j + 1)]
        (fun ω => blockMass (fun t => e t ω) ⌈C₀ * H ω⌉₊ j)) →
      (∀ j, positiveConditionalMoment m μ
        (fun ω => ENNReal.ofReal (|blockMass (fun t => e t ω) ⌈C₀ * H ω⌉₊ j| ^ p))
        ≤ᵐ[μ] fun _ => ENNReal.ofReal C) →
      (∀ j, (fun _ => c) ≤ᵐ[μ]
        μ[(fun ω => blockMass (fun t => e t ω) ⌈C₀ * H ω⌉₊ j) | F j]) →
      μ[({ω | ∃ T : ℕ, (∑ t ∈ Finset.range T, e t ω) <
        (c / 2) / Real.log 2 * Real.log (1 + (T : ℝ) / H ω) - R'}).indicator
        (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ] fun _ => η := by
  obtain ⟨R', hR', htail⟩ := actual_dyadic_energy_high_probability μ p C c η (C₀ + 1)
    hp hp2 hC hc hη (by linarith)
  refine ⟨R', hR', ?_⟩
  intro F m hm
  letI : MeasurableSpace Ω := mΩ
  intro e H he he0 hH hH1 hW hmom hdrift
  have hNpos (ω : Ω) : 0 < ⌈C₀ * H ω⌉₊ := (dyadic_base_ceiling C₀ (H ω) hC₀ (hH1 ω)).1
  have hNH (ω : Ω) : (⌈C₀ * H ω⌉₊ : ℝ) ≤ (C₀ + 1) * H ω :=
    (dyadic_base_ceiling C₀ (H ω) hC₀ (hH1 ω)).2
  exact htail F m hm e (fun ω => ⌈C₀ * H ω⌉₊) H he he0 hH hNpos
    (fun ω => lt_of_lt_of_le zero_lt_one (hH1 ω)) hNH hW hmom hdrift

end GramCov.BlockLower
