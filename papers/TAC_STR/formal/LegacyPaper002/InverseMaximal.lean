import LegacyPaper002.SpectralSum

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment
universe u

/-- Closed strong dimension induction. No lower-dimensional assertion is a premise. -/
theorem normalized_inverse_maximal (d : ℕ) (p C₂ Cₛ : ℝ)
    (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ) :
    ∀ K c : ℝ, 1 ≤ K → 0 < c → c ≤ 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
        (μ : Measure Ω) [IsFiniteMeasure μ], NormalizedInverseAssertion μ d K c p C₂ Cₛ C := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro K c hK hc hc1
    cases d with
    | zero =>
      refine ⟨0,le_rfl,?_⟩
      intro Ω mΩ μ inst F M
      have he : M.normalizedMaximum=(fun _ => 0) := by
        funext ω
        apply le_antisymm
        · apply iSup_le
          intro t
          have hz : WithLp.toLp 2 (CFC.sqrt (M.prior ω)*ᵥ((M.information t ω)⁻¹*ᵥM.score t ω))=0 := Subsingleton.elim _ _
          simp only [hz,norm_zero,Real.zero_rpow (by linarith : p ≠ 0),ENNReal.ofReal_zero,le_refl]
        · exact bot_le
      rw [he]
      simpa only [ENNReal.ofReal_zero] using (positive_moment_const (F 0) μ (F.le 0) 0).le
    | succ n =>
      have hib : InverseMomentBelow.{u} (n+1) p C₂ Cₛ := fun l hl => ih l hl
      obtain ⟨C,hC,hE⟩ := euclidean_from_dimension_induction n K c p C₂ Cₛ hK hc hc1 hp hC₂ hCₛ hib
      refine ⟨C,hC,normalized_of_unit_prior_bound (n+1) K c p C₂ Cₛ C ?_⟩
      intro Ω mΩ μ inst F M hlower
      have hlow (ω : Ω) : quadraticLower 1 (M.prior ω) := by
        intro x
        simpa only [one_mul,coordinateSquare,dotProduct,pow_two] using hlower ω x
      have h := @hE Ω mΩ μ inst F M 1 zero_lt_one hlow
      simpa only [Real.one_rpow,mul_one] using h

/-- Original Lemma D.1, including both infinite-horizon assertions and uniform constants. -/
theorem inverse_matrix_maximal (d : ℕ) (K c p C₂ Cₛ : ℝ)
    (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1) (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (M : InverseMomentModel μ F d K c p C₂ Cₛ),
      (positiveConditionalMoment (F 0) μ M.normalizedMaximum ≤ᵐ[μ] fun _ => ENNReal.ofReal C) ∧
      (∀ L : ℝ, 0 < L → (∀ ω, quadraticLower L (M.prior ω)) →
        positiveConditionalMoment (F 0) μ M.euclideanMaximum ≤ᵐ[μ]
          fun _ => ENNReal.ofReal (C*L^(-p/2))) := by
  obtain ⟨C,hC,hnorm⟩ := normalized_inverse_maximal.{u} d p C₂ Cₛ hp hC₂ hCₛ K c hK hc hc1
  refine ⟨C,hC,?_⟩
  intro Ω mΩ μ inst F M
  have hn := @hnorm Ω mΩ μ inst F M
  refine ⟨hn,?_⟩
  intro L hL hlower
  have hpoint (ω : Ω) : M.euclideanMaximum ω ≤ ENNReal.ofReal (L^(-p/2))*M.normalizedMaximum ω := by
    apply iSup_le
    intro t
    have h := sqrt_lower_power (M.prior ω) (M.prior_positive ω) L p hL (by linarith)
      (fun x => by simpa only [coordinateSquare,dotProduct,pow_two] using hlower ω x) ((M.information t ω)⁻¹*ᵥM.score t ω)
    have hh := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _)] at hh
    exact hh.trans (mul_le_mul_left' (le_iSup (fun t : ℕ => ENNReal.ofReal
      (‖WithLp.toLp 2 (CFC.sqrt (M.prior ω)*ᵥ((M.information t ω)⁻¹*ᵥM.score t ω))‖^p)) t) _)
  have hs := matrix_sqrt_measurable M.prior (M.prior_measurable.mono (F.le 0) le_rfl)
    (fun ω => (M.prior_positive ω).posSemidef)
  have hNm : Measurable M.normalizedMaximum := Measurable.iSup (fun n =>
    ((euclidean_norm_measurable _ (measurable_matrix_mulVec d _ _ hs (M.inverse_score_measurable n))).pow_const p).ennreal_ofReal)
  have hm := positive_moment_mono (F 0) μ (F.le 0) _ _ M.euclidean_maximum_measurable
    (measurable_const.mul hNm) (ae_of_all μ hpoint)
  have hpull := positive_moment_pullout (F 0) μ (F.le 0) M.normalizedMaximum
    (fun _ => ENNReal.ofReal (L^(-p/2))) hNm measurable_const
  filter_upwards [hm,hpull,hn] with ω hm hpull hn
  rw [hpull] at hm
  have hh := hm.trans (mul_le_mul_left' hn _)
  simpa only [← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _),mul_comm] using hh

namespace InverseMomentModel
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}

/-- Enlarge moment constants only; all original random data are unchanged. -/
noncomputable def nonnegativeMoments (M : InverseMomentModel μ F d K c p C₂ Cₛ) :
    InverseMomentModel μ F d K c p (max C₂ 0) (max Cₛ 0) where
  prior := M.prior
  known := M.known
  actual := M.actual
  score := M.score
  prior_measurable := M.prior_measurable
  prior_positive := M.prior_positive
  known_measurable := M.known_measurable
  known_positive := M.known_positive
  actual_measurable := M.actual_measurable
  actual_positive := M.actual_positive
  dominated := M.dominated
  lower := M.lower
  martingale := M.martingale
  zero := M.zero
  second := by
    intro n a ha
    filter_upwards [M.second n a ha] with ω h
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by simpa only [star_trivial] using (M.actual_positive n ω).2 (a ω))
  high := by
    intro n a ha
    filter_upwards [M.high n a ha] with ω h
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by simpa only [star_trivial] using (M.actual_positive n ω).2 (a ω)) _)

end InverseMomentModel

/-- Original D.1 with no sign restriction added to the finite moment constants. -/
theorem known_increment_maximal (d : ℕ) (K c p C₂ Cₛ : ℝ)
    (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1) (hp : 2 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (M : InverseMomentModel μ F d K c p C₂ Cₛ),
      (positiveConditionalMoment (F 0) μ M.normalizedMaximum ≤ᵐ[μ] fun _ => ENNReal.ofReal C) ∧
      (∀ L : ℝ, 0 < L → (∀ ω, quadraticLower L (M.prior ω)) →
        positiveConditionalMoment (F 0) μ M.euclideanMaximum ≤ᵐ[μ]
          fun _ => ENNReal.ofReal (C*L^(-p/2))) := by
  obtain ⟨C,hC,h⟩ := inverse_matrix_maximal.{u} d K c p (max C₂ 0) (max Cₛ 0)
    hK hc hc1 hp (le_max_right _ _) (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro Ω mΩ μ inst F M
  exact @h Ω mΩ μ inst F M.nonnegativeMoments

end Paper002.Moment
