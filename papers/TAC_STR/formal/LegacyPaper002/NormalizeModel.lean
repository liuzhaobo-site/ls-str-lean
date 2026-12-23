import LegacyPaper002.WindowAssembly

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment
universe u

theorem invertible_congruence_positive {d : ℕ} (Q A : Mat d) (hQ : IsUnit Q) (hA : A.PosDef) :
    (Qᵀ*A*Q).PosDef := by
  refine ⟨?_,?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.isHermitian_conjTranspose_mul_mul Q hA.1
  · intro x hx
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hQ
    have hne : Q*ᵥx ≠ 0 := fun he => hx (hinj (by simpa only [mulVec_zero] using he))
    simpa only [star_trivial,congruence_pairing] using hA.2 _ hne

namespace InverseMomentModel
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}

noncomputable def restrictInitial (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (S : Set Ω) (hS : MeasurableSet[F 0] S) : InverseMomentModel (μ.restrict S) F d K c p C₂ Cₛ where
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
  martingale := vector_martingale_restrict_initial M.martingale S hS
  zero := M.zero
  second := by
    intro n a ha
    have hd : Measurable (fun ω => a ω ⬝ᵥ(M.score (n+1) ω-M.score n ω)) :=
      measurable_dot_product d a _ (ha.mono (F.le n) le_rfl)
        (((M.martingale.stronglyMeasurable (n+1)).measurable.mono (F.le (n+1)) le_rfl).sub
          ((M.martingale.stronglyMeasurable n).measurable.mono (F.le n) le_rfl))
    have hr := positive_moment_restrict (F n) μ (F.le n) _ ((hd.pow_const 2).ennreal_ofReal)
      S (F.mono (Nat.zero_le n) _ hS)
    filter_upwards [hr,ae_restrict_of_ae (M.second n a ha)] with ω hr h
    exact hr.le.trans h
  high := by
    intro n a ha
    have hd : Measurable (fun ω => a ω ⬝ᵥ(M.score (n+1) ω-M.score n ω)) :=
      measurable_dot_product d a _ (ha.mono (F.le n) le_rfl)
        (((M.martingale.stronglyMeasurable (n+1)).measurable.mono (F.le (n+1)) le_rfl).sub
          ((M.martingale.stronglyMeasurable n).measurable.mono (F.le n) le_rfl))
    have hr := positive_moment_restrict (F n) μ (F.le n) _ (((continuous_abs.measurable.comp hd).pow_const p).ennreal_ofReal)
      S (F.mono (Nat.zero_le n) _ hS)
    filter_upwards [hr,ae_restrict_of_ae (M.high n a ha)] with ω hr h
    exact hr.le.trans h

noncomputable def congruenceBounded (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (Q : Ω → Mat d) (hQ : Measurable[F 0] Q) (hunit : ∀ ω, IsUnit (Q ω))
    (hbound : ∀ i j, ∃ B : ℝ, ∀ᵐ ω ∂μ, ‖Q ω i j‖ ≤ B) :
    InverseMomentModel μ F d K c p C₂ Cₛ where
  prior := fun ω => (Q ω)ᵀ*M.prior ω*Q ω
  known := fun n ω => (Q ω)ᵀ*M.known n ω*Q ω
  actual := fun n ω => (Q ω)ᵀ*M.actual n ω*Q ω
  score := fun n ω => (Q ω)ᵀ*ᵥM.score n ω
  prior_measurable := congruence_measurable (mΩ := F 0) _ _ hQ M.prior_measurable
  prior_positive := fun ω => invertible_congruence_positive _ _ (hunit ω) (M.prior_positive ω)
  known_measurable := fun n => congruence_measurable (mΩ := F 0) _ _ hQ (M.known_measurable n)
  known_positive := fun n ω => by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (M.known_positive n ω).conjTranspose_mul_mul_same (Q ω)
  actual_measurable := fun n => congruence_measurable (mΩ := F n) _ _ (hQ.mono (F.mono (Nat.zero_le n)) le_rfl) (M.actual_measurable n)
  actual_positive := fun n ω => by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (M.actual_positive n ω).conjTranspose_mul_mul_same (Q ω)
  dominated := fun n ω x => by simpa only [congruence_pairing] using M.dominated n ω (Q ω*ᵥx)
  lower := fun n ω x => by simpa only [congruence_prefix,congruence_pairing] using M.lower n ω (Q ω*ᵥx)
  martingale := by
    apply initial_matrix_martingale M.martingale (fun ω => (Q ω)ᵀ)
    · letI : MeasurableSpace Ω := F 0
      apply measurable_pi_lambda
      intro i
      apply measurable_pi_lambda
      intro j
      exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hQ)
    · intro i j
      simpa only [Matrix.transpose_apply] using hbound j i
  zero := fun ω => by simp only [M.zero ω,mulVec_zero]
  second := by
    intro n a ha
    have hQa : Measurable[F n] (fun ω => Q ω *ᵥ a ω) :=
      @measurable_matrix_mulVec Ω (F n) d Q a (hQ.mono (F.mono (Nat.zero_le n)) le_rfl) ha
    have h := M.second n _ hQa
    simpa only [← mulVec_sub,transpose_projection_pairing,congruence_pairing] using h
  high := by
    intro n a ha
    have hQa : Measurable[F n] (fun ω => Q ω *ᵥ a ω) :=
      @measurable_matrix_mulVec Ω (F n) d Q a (hQ.mono (F.mono (Nat.zero_le n)) le_rfl) ha
    have h := M.high n _ hQa
    simpa only [← mulVec_sub,transpose_projection_pairing,congruence_pairing] using h


end InverseMomentModel
end Paper002.Moment
