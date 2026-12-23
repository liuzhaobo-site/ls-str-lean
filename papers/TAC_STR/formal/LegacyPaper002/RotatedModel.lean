import LegacyPaper002.OrthogonalFrame
import Mathlib.MeasureTheory.SpecificCodomains.Pi

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment

/-- Genuine vector martingale assembly from its actual coordinate martingales. -/
theorem coordinatewise_vector_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} {F : Filtration ℕ mΩ}
    (N : ℕ → Ω → Vec d) (h : ∀ l, Martingale (fun n ω => N n ω l) F μ) : Martingale N F μ := by
  have hm (n : ℕ) : Measurable[F n] (N n) := by
    letI : MeasurableSpace Ω := F n
    apply measurable_pi_lambda
    intro l
    exact ((h l).adapted n).measurable
  have hi (n : ℕ) : Integrable (N n) μ := integrable_pi_iff.mpr (fun l => (h l).integrable n)
  refine ⟨fun n => (hm n).stronglyMeasurable,?_⟩
  intro i j hij
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le i) (hi j)
    (fun S _ _ => (hi i).integrableOn) _ (hm i).aestronglyMeasurable
  intro S hS _
  ext l
  rw [eval_integral (fun l => ((h l).integrable i).restrict),
    eval_integral (fun l => ((h l).integrable j).restrict)]
  exact (h l).setIntegral_eq hij hS

theorem initial_matrix_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} {F : Filtration ℕ mΩ}
    {N : ℕ → Ω → Vec d} (hN : Martingale N F μ) (Q : Ω → Mat d)
    (hQ : Measurable[F 0] Q)
    (hbound : ∀ i j, ∃ K : ℝ, ∀ᵐ ω ∂μ, ‖Q ω i j‖ ≤ K) :
    Martingale (fun n ω => Q ω *ᵥ N n ω) F μ := by
  apply coordinatewise_vector_martingale
  intro i
  exact initial_projection_martingale hN (fun ω => Q ω i)
    ((measurable_pi_apply i).comp hQ) (hbound i)

theorem orthogonal_entry_bound {d : ℕ} (Q : Mat d) (hQ : Qᵀ*Q=1) (i j : Fin d) : |Q i j| ≤ 1 := by
  let v : Vec d := fun i => Q i j
  have hv : v ⬝ᵥ v = 1 := by
    have h := congrFun (congrFun hQ j) j
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,v,dotProduct] using h
  have he : ‖WithLp.toLp 2 v‖^2 = 1 := by
    rw [← coordinate_square_euclidean]
    simpa only [coordinateSquare,dotProduct,pow_two] using hv
  have hn : ‖WithLp.toLp 2 v‖ ≤ 1 := by nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  exact (euclidean_coordinate_abs_le v i).trans hn

theorem congruence_pairing {d : ℕ} (Q A : Mat d) (x y : Vec d) :
    x ⬝ᵥ ((Qᵀ*A*Q) *ᵥ y) = (Q*ᵥx) ⬝ᵥ (A*ᵥ(Q*ᵥy)) := by
  simp only [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

theorem congruence_positive {d : ℕ} (Q A : Mat d) (hQ : Qᵀ*Q=1) (hA : A.PosDef) :
    (Qᵀ*A*Q).PosDef := by
  refine ⟨?_,?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.isHermitian_conjTranspose_mul_mul Q hA.1
  · intro x hx
    have hQx : Q*ᵥx ≠ 0 := by
      intro hz
      have he : Qᵀ*ᵥ(Q*ᵥx)=x := by rw [mulVec_mulVec,hQ,one_mulVec]
      rw [hz,mulVec_zero] at he
      exact hx he.symm
    simpa only [star_trivial,congruence_pairing] using hA.2 (Q*ᵥx) hQx

theorem congruence_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (Q A : Ω → Mat d) (hQ : Measurable Q) (hA : Measurable A) :
    Measurable (fun ω => (Q ω)ᵀ*A ω*Q ω) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  apply Finset.measurable_sum
  intro k hk
  apply Measurable.mul
  · apply Finset.measurable_sum
    intro l hl
    exact ((measurable_pi_apply i).comp ((measurable_pi_apply l).comp hQ)).mul
      ((measurable_pi_apply k).comp ((measurable_pi_apply l).comp hA))
  · exact (measurable_pi_apply j).comp ((measurable_pi_apply k).comp hQ)

theorem congruence_prefix {d : ℕ} (Q A : Mat d) (H : ℕ → Mat d) (n : ℕ) :
    informationPrefix (Qᵀ*A*Q) (fun j => Qᵀ*H j*Q) n = Qᵀ*informationPrefix A H n*Q := by
  simp only [informationPrefix,Matrix.mul_add,Matrix.add_mul,Finset.mul_sum,Finset.sum_mul]

theorem transpose_projection_pairing {d : ℕ} (Q : Mat d) (x y : Vec d) :
    x ⬝ᵥ (Qᵀ *ᵥ y) = (Q *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec,vecMul_transpose]

namespace InverseMomentModel
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}

/-- Actual bounded initial orthogonal change of coordinates; no moment estimates are fields. -/
noncomputable def rotate (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (Q : Ω → Mat d) (hQ : Measurable[F 0] Q) (horth : ∀ ω, (Q ω)ᵀ*Q ω=1) :
    InverseMomentModel μ F d K c p C₂ Cₛ where
  prior := fun ω => (Q ω)ᵀ*M.prior ω*Q ω
  known := fun n ω => (Q ω)ᵀ*M.known n ω*Q ω
  actual := fun n ω => (Q ω)ᵀ*M.actual n ω*Q ω
  score := fun n ω => (Q ω)ᵀ*ᵥM.score n ω
  prior_measurable := congruence_measurable (mΩ := F 0) _ _ hQ M.prior_measurable
  prior_positive := fun ω => congruence_positive _ _ (horth ω) (M.prior_positive ω)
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
      refine ⟨1,ae_of_all μ (fun ω => ?_)⟩
      simpa only [Matrix.transpose_apply,Real.norm_eq_abs] using orthogonal_entry_bound (Q ω) (horth ω) j i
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

theorem rotate_information (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (Q : Ω → Mat d) (hQ : Measurable[F 0] Q) (horth : ∀ ω, (Q ω)ᵀ*Q ω=1) (n : ℕ) (ω : Ω) :
    (M.rotate Q hQ horth).information n ω = (Q ω)ᵀ*M.information n ω*Q ω :=
  congruence_prefix _ _ _ n

end InverseMomentModel
end Paper002.Moment
