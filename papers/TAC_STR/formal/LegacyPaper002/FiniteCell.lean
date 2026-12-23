import LegacyPaper002.CrossModel
import LegacyPaper002.FiniteTail
import LegacyPaper002.DyadicPartition

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace Paper002.Moment
universe u

namespace InverseMomentModel
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}

theorem pairing_measurable (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (a : Ω → Vec d) (ha : Measurable a) (τ : Ω → ℕ) (hτ : Measurable τ) :
    Measurable (fun ω => |a ω ⬝ᵥ ((M.information (τ ω) ω)⁻¹ *ᵥ M.score (τ ω) ω)|) := by
  exact continuous_abs.measurable.comp (measurable_dot_product d a _ ha (measurable_matrix_mulVec d _ _
    ((measurable_matrix_inverse d).comp (M.selected_information_measurable τ hτ))
    (M.selected_score_measurable τ hτ)))

end InverseMomentModel

theorem finite_interval_cell_from_induction (ambient d : ℕ) (hd : d < ambient)
    (K c p C₂ Cₛ : ℝ) (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (ih : InverseMomentBelow.{u} ambient p C₂ Cₛ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (M : InverseMomentModel μ F d K c p C₂ Cₛ)
      (b : ℕ → Ω → ℝ) (_ : ∀ j, Measurable[F 0] (b j)) (_ : ∀ j ω, 0 ≤ b j ω)
      (B : ℕ → Ω → Vec d) (_ : ∀ j, Measurable (B j)) (δ : ℕ → Ω → ℝ)
      (_ : ∀ j ω, (bordered (M.actual j ω) (B j ω) (δ j ω)).PosSemidef)
      (_ : ∀ j ω, δ j ω ≤ K * b j ω)
      (T : Ω → ℕ) (_ : Measurable[F 0] T) (a z : Ω → ℝ)
      (_ : Measurable[F 0] a) (_ : Measurable[F 0] z)
      (_ : ∀ ω, 0 ≤ a ω) (_ : ∀ ω, a ω ≤ z ω),
      positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal
        (finiteTailMaximum (fun t ω => |intervalCross a z b B T ω ⬝ᵥ
          ((M.information t ω)⁻¹ *ᵥ M.score t ω)|)
          (fun ω => intervalEnd (a ω) (z ω) (fun j => b j ω) (T ω)) T ω ^ p)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (C * (z ω-a ω) ^ (p/2)) := by
  obtain ⟨C,hC,hbound⟩ := interval_cell_from_induction ambient d hd K c p C₂ Cₛ
    hK hc hc1 hp hC₂ hCₛ ih
  refine ⟨C,hC,?_⟩
  intro Ω mΩ μ inst F M b hbm hb B hBm δ hblock hδ T hT a z ham hzm ha haz
  let r := fun ω => intervalEnd (a ω) (z ω) (fun j => b j ω) (T ω)
  have hr : Measurable r := (interval_end_random_measurable (mΩ := F 0) a z b T ham hzm hbm hT).mono (F.le 0) le_rfl
  let A := intervalCross a z b B T
  have hA : Measurable A := interval_cross_measurable a z b B T
    (ham.mono (F.le 0) le_rfl) (hzm.mono (F.le 0) le_rfl)
    (fun j => (hbm j).mono (F.le 0) le_rfl) hBm (hT.mono (F.le 0) le_rfl)
  let X := fun t ω => |A ω ⬝ᵥ ((M.information t ω)⁻¹ *ᵥ M.score t ω)|
  have hXm (t : ℕ) : Measurable (X t) := M.pairing_measurable A hA (fun _ => t) measurable_const
  have hY (n : ℕ) : Measurable (fun ω => ENNReal.ofReal (X (r ω+n) ω ^ p)) :=
    (M.pairing_measurable A hA (fun ω => r ω+n) (hr.add measurable_const)).pow_const p |>.ennreal_ofReal
  have hm := positive_moment_mono (F 0) μ (F.le 0) _ _
    ((finite_tail_measurable X hXm r T hr (hT.mono (F.le 0) le_rfl)).pow_const p).ennreal_ofReal
    (Measurable.iSup hY) (ae_of_all μ (finite_tail_power_bound X r T p (by linarith)))
  exact hm.trans (@hbound Ω mΩ μ inst F M b hbm hb B hBm δ hblock hδ T hT a z ham hzm ha haz)

end Paper002.Moment
