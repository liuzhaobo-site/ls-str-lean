import LegacyPaper002.WindowMoments

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment
universe u

/-- Actual source spectral-window numerators, including construction of the same random frame. -/
theorem spectral_window_numerator_moments (ambient l : ℕ) (hl : l < ambient)
    (K c p C₂ Cₛ : ℝ) (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (ih : InverseMomentBelow.{u} ambient p C₂ Cₛ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (M : InverseMomentModel μ F ambient K c p C₂ Cₛ)
      (e : Fin l ↪ Fin ambient) (j : Fin ambient)
      (T : Ω → ℕ) (_ : Measurable[F 0] T) (L : ℝ) (_ : 0 < L) (k : ℕ),
      ∃ (Q : Ω → Mat ambient) (hQ : Measurable[F 0] Q) (horth : ∀ ω, (Q ω)ᵀ*Q ω=1),
      let N := M.rotate Q hQ horth
      let R := finiteLast (M.spectralWindow L k) T
      let S := {ω | ∃ s : ℕ, s ≤ T ω ∧ M.spectralWindow L k s ω}
      (positiveConditionalMoment (F 0) μ (S.indicator (fun ω => ENNReal.ofReal
        (finiteTailMaximum (fun t ω => |(fun i => N.information t ω (e i) j) ⬝ᵥ
          (((N.information t ω).submatrix e e)⁻¹*ᵥ(fun i => N.score t ω (e i)))|)
          (fun _ => 0) R ω ^ p))) ≤ᵐ[μ] fun _ => ENNReal.ofReal (C*((2 : ℝ)^k*L)^(p/2))) ∧
      (positiveConditionalMoment (F 0) μ (S.indicator (fun ω => ENNReal.ofReal
        (finiteTailMaximum (fun t ω => |N.score t ω j|) (fun _ => 0) R ω ^ p))) ≤ᵐ[μ]
          fun _ => ENNReal.ofReal (C*((2 : ℝ)^k*L)^(p/2))) := by
  obtain ⟨C,hC,hbound⟩ := last_block_numerator_event_moments ambient l hl K c p C₂ Cₛ
    hK hc hc1 hp hC₂ hCₛ ih
  refine ⟨C,hC,?_⟩
  intro Ω mΩ μ inst F M e j T hT L hL k
  obtain ⟨Q,hQ,horth,hframe⟩ := M.spectral_window_frame j L hL k T hT
  refine ⟨Q,hQ,horth,?_⟩
  let N := M.rotate Q hQ horth
  let R := finiteLast (M.spectralWindow L k) T
  let S := {ω | ∃ s : ℕ, s ≤ T ω ∧ M.spectralWindow L k s ω}
  have hR : Measurable[F 0] R := (M.spectral_window_first_last L k T hT).2
  have hS : MeasurableSet[F 0] S := M.spectral_window_event_measurable L k T hT
  have he (ω : Ω) : N.referenceInformation (R ω) ω =
      (Q ω)ᵀ*M.referenceInformation (R ω) ω*Q ω := congruence_prefix _ _ _ _
  have hdiag (ω : Ω) (hω : ω ∈ S) : N.referenceInformation (R ω) ω j j ≤ 2*((2 : ℝ)^k*L) := by
    rw [he]
    exact (hframe ω hω (R ω) le_rfl).le
  exact @hbound Ω mΩ μ inst F N e j R hR S hS ((2 : ℝ)^k*L)
    (mul_pos (pow_pos (by norm_num) k) hL) hdiag

end Paper002.Moment
