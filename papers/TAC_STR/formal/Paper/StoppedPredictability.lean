import Paper.SourcePredictability
import Paper.StoppedWeightedNoise
import Paper.ActualReferenceUniform

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open Paper002.Moment.BurstWindow GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators ENNReal ProbabilityTheory MatrixOrder
namespace GramCov.LocalEnergy

theorem coordinate_vector_measurable {Ω : Type*} [MeasurableSpace Ω] {m a : ℕ}
    (e : Ω → Coordinates m a) (he : Measurable e) :
    Measurable (fun ω => coordinateVector (e ω)) := by
  have hc : Continuous (fun x : Coordinates m a => coordinateVector x) := by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [coordinateVector, Fin.append_left] using
        (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) j).comp continuous_fst
    · simpa only [coordinateVector, Fin.append_right] using
        (PiLp.continuous_apply 2 (fun _ : Fin a => ℝ) j).comp continuous_snd
  exact hc.measurable.comp he

theorem coordinate_scaling_measurable {Ω : Type*} [MeasurableSpace Ω] {m a : ℕ}
    (e : Ω → Coordinates m a) (he : Measurable e) :
    Measurable (fun ω => coordinateScaling (e ω)) := by
  have hc : Continuous (fun x : Coordinates m a => coordinateScaling x) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [coordinateScaling, Matrix.diagonal_apply]
    split_ifs with hij
    · refine Fin.addCases (fun u => ?_) (fun u => ?_) i
      · simpa only [Fin.append_left] using continuous_const
      · simpa only [Fin.append_right] using continuous_fst.norm
    · exact continuous_const
  exact hc.measurable.comp he

theorem quadratic_domination_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (A B : Ω → Mat d) (c : ℝ) (hA : Measurable A) (hB : Measurable B) :
    MeasurableSet {ω | ∀ x : Vec d, c * (x ⬝ᵥ (A ω *ᵥ x)) ≤ x ⬝ᵥ (B ω *ᵥ x)} := by
  have hc : IsClosed {M : Mat d | ∀ x : Vec d, 0 ≤ x ⬝ᵥ (M *ᵥ x)} := by
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro x
    apply isClosed_le <;> fun_prop
  have hm : Measurable (fun ω => B ω - c • A ω) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB)).sub
      (measurable_const.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)))
  simpa only [Set.preimage_setOf_eq, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using hc.measurableSet.preimage hm

theorem reference_envelope_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (A : Ω → Mat d) (P : Mat d) (r : ℕ → Ω → Vec d) (H : Ω → ℝ)
    (hA : Measurable A) (hr : ∀ j, Measurable (r j)) (hH : Measurable H) (N : ℕ) :
    Measurable (fun ω => referenceEnvelope (A ω) P (fun j => r j ω) (H ω) N) := by
  have hs (i j : Fin d) : Measurable (fun ω => ∑ l ∈ Finset.range N, r l ω i * r l ω j) :=
    Finset.measurable_sum _ (fun l _ => ((measurable_pi_apply i).comp (hr l)).mul
      ((measurable_pi_apply j).comp (hr l)))
  have hlog : Measurable (fun ω => Real.log (1+(N:ℝ)/H ω)) :=
    (measurable_const.add (measurable_const.div hH)).log
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  simp only [referenceEnvelope, GramCov.initialReferenceEnvelope, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.vecMulVec_apply]
  exact ((((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).add measurable_const).add
    (hs i j)).add (hlog.mul_const ((1-P) i j))

noncomputable def sourceAdmissible {Ω : Type*} {m a : ℕ}
    (e : ℕ → Ω → Coordinates m a) (gain : ℕ → Ω → ℝ)
    (B M : ℕ → Ω → Mat (m+a)) (D0 H : Ω → ℝ) (δ c C : ℝ) (j : ℕ) (ω : Ω) : Prop :=
  ‖e j ω‖ ≤ δ ∧ gain j ω ≠ 0 ∧
    (∀ x : Vec (m+a), c * (x ⬝ᵥ (B j ω *ᵥ x)) ≤ x ⬝ᵥ (M j ω *ᵥ x)) ∧
    coordinateVector (e j ω) ⬝ᵥ (M j ω *ᵥ coordinateVector (e j ω)) ≤
      C * (D0 ω + Real.log (1+(j:ℝ)/H ω))

theorem source_admissible_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {m a : ℕ}
    (F : Filtration ℕ mΩ) (e : ℕ → Ω → Coordinates m a) (gain : ℕ → Ω → ℝ)
    (B M : ℕ → Ω → Mat (m+a)) (D0 H : Ω → ℝ) (δ c C : ℝ)
    (he : ∀ j, Measurable[F j] (e j)) (hg : ∀ j, Measurable[F j] (gain j))
    (hB : ∀ j, Measurable[F j] (B j)) (hM : ∀ j, Measurable[F j] (M j))
    (hD0 : Measurable[F 0] D0) (hH : Measurable[F 0] H) (j : ℕ) :
    MeasurableSet[F j] {ω | sourceAdmissible e gain B M D0 H δ c C j ω} := by
  letI : MeasurableSpace Ω := F j
  have hv := coordinate_vector_measurable (e j) (he j)
  have hV := Paper002.measurable_dot_product _ _ _ hv
    (Paper002.measurable_matrix_mulVec _ _ _ (hM j) hv)
  exact (measurableSet_le (he j).norm measurable_const).inter
    ((((hg j) (measurableSet_singleton (0 : ℝ))).compl).inter
      ((quadratic_domination_measurable (B j) (M j) c (hB j) (hM j)).inter
        (measurableSet_le hV (measurable_const.mul
          ((hD0.mono (F.mono (Nat.zero_le j)) le_rfl).add
            (measurable_const.add (measurable_const.div
              (hH.mono (F.mono (Nat.zero_le j)) le_rfl))).log)))))

theorem source_true_reference_initial_measurable {Ω : Type*} [MeasurableSpace Ω]
    (p q d : ℕ) (truth : Vec (p+(q+1)))
    (Γ : Matrix (Fin (p+(q+1))) (Fin d) ℝ) (r : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (r j)) (N : ℕ) :
    Measurable (fun ω => Γᵀ *ᵥ Paper002.closedPhi p q
      (fixedStateRun p q truth truth (fun j => r j ω) 0 N) (r N ω)) := by
  apply fixed_matrix_mulVec_measurable Γᵀ
  apply Paper002.measurable_closed_phi p q
  · exact fixed_state_run_measurable p q truth (fun _ => truth) r 0 measurable_const N
      (fun j _ => hr j) (fun _ _ => measurable_const)
  · exact hr N

theorem source_true_reference_coordinate_bound (p q d : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ, ‖z‖ ≤ 1 → ((impulseInputPolynomial p q truth).map Complex.ofRealHom).eval z ≠ 0)
    (Γ : Matrix (Fin (p+(q+1))) (Fin d) ℝ) (Y : ℝ) (hY : 0 ≤ Y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : ℕ → ℝ), (∀ j, |r j| ≤ Y) → ∀ N : ℕ,
      coordinateSquare (Γᵀ *ᵥ Paper002.closedPhi p q
        (fixedStateRun p q truth truth r 0 N) (r N)) ≤ B := by
  obtain ⟨Ct,hCt,ht⟩ := actual_true_reference_uniform p q truth hmin
  let κ := ‖GramCov.euclideanOperator Γᵀ‖
  refine ⟨(κ * Ct * Y)^2, sq_nonneg _, ?_⟩
  intro r hr N
  rw [coordinate_square_euclidean]
  have hb := (GramCov.euclideanOperator Γᵀ).le_opNorm
    (WithLp.toLp 2 (Paper002.closedPhi p q (fixedStateRun p q truth truth r 0 N) (r N)))
  rw [GramCov.euclidean_operator_apply] at hb
  have hu : ‖WithLp.toLp 2 (Γᵀ *ᵥ Paper002.closedPhi p q (fixedStateRun p q truth truth r 0 N) (r N))‖ ≤ κ * Ct * Y :=
    hb.trans ((mul_le_mul_of_nonneg_left (ht r Y hY hr N) (norm_nonneg _)).trans_eq (by dsimp only [κ]; ring))
  exact pow_le_pow_left₀ (norm_nonneg _) hu 2

theorem source_scaled_gain_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (Γ : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (s₀ : Ω → Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable[F 0] (r j))
    (hw : ∀ j, Measurable[F (j+1)] (w j)) (N : ℕ) :
    Measurable[F N] (fun ω => coordinateSquare
      (coordinateScaling (canonicalError p q m k truth
        (Paper002.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) N).1.1 Ac Bc S W hbij) *ᵥ
          actualGain (Γᵀ * (s₀ ω).1.2 * Γ)
            (fun j => Γᵀ *ᵥ Paper002.closedTrajectory p q truth (s₀ ω)
              (fun i => r i ω) (fun i => w i ω) j) N)) := by
  let A := fun ω => Γᵀ * (s₀ ω).1.2 * Γ
  let φ := fun j ω => Γᵀ *ᵥ Paper002.closedTrajectory p q truth (s₀ ω)
    (fun i => r i ω) (fun i => w i ω) j
  have hA : Measurable[F 0] A := @fixed_congruence_measurable Ω (F 0) _ _ Γ _ hs.fst.snd
  have hφ : ∀ j, Measurable[F j] (φ j) := fun j =>
    source_coordinate_regressor_adapted F p q _ truth Γ s₀ hs r w hr hw j
  have hg := actual_gain_predictable F A φ hA hφ N
  have hJ := @coordinate_scaling_measurable Ω (F N) _ _ _ (source_coordinate_error_adapted F p q m k truth Ac Bc S W hbij s₀ hs r w hr hw N)
  have hJG := @Paper002.measurable_matrix_mulVec Ω (F N) _ _ _ hJ hg
  simpa only [coordinate_square_euclidean] using (@euclidean_norm_measurable Ω (F N) _ _ hJG).pow_const 2

end GramCov.LocalEnergy
