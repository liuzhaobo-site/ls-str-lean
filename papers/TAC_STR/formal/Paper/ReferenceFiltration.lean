import Paper.ClosedLoop

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory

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

theorem closed_run_full_reference_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j)) (n : ℕ) :
    Measurable[fullReferenceFiltration r w hr hw n] (fun ω =>
      closedRun p q truth s₀ (fun j => r j ω) (fun j => w j ω) n) := by
  exact closed_run_adapted (fullReferenceFiltration r w hr hw) p q truth s₀ r w
    (fun j => full_reference_measurable r w hr hw j 0)
    (full_reference_innovation_measurable r w hr hw) n

theorem closed_phi_full_reference_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j)) (n : ℕ) :
    Measurable[fullReferenceFiltration r w hr hw n] (fun ω =>
      closedTrajectory p q truth s₀ (fun j => r j ω) (fun j => w j ω) n) := by
  exact closed_phi_adapted (fullReferenceFiltration r w hr hw) p q truth s₀ r w
    (fun j => full_reference_measurable r w hr hw j 0)
    (full_reference_innovation_measurable r w hr hw) n

theorem closed_residual_full_reference_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j)) (n : ℕ) :
    Measurable[fullReferenceFiltration r w hr hw n] (fun ω =>
      closedResidual p q truth s₀ (fun j => r j ω) (fun j => w j ω) n) := by
  exact closed_residual_adapted (fullReferenceFiltration r w hr hw) p q truth s₀ r w
    (fun j => full_reference_measurable r w hr hw j 0)
    (full_reference_innovation_measurable r w hr hw) n

end GramCov
