import Paper.RetainedMatrix
import Paper.ReferenceFiltration

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory Filter
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology

noncomputable def firstBadExit {Ω : Type*} (B : ℕ → Set Ω) (ω : Ω) : WithTop ℕ := by
  classical
  exact if h : ∃ n, ω ∈ B n then (Nat.find h : WithTop ℕ) else ⊤

theorem before_first_bad_exit {Ω : Type*} (B : ℕ → Set Ω) (ω : Ω) (n : ℕ) :
    (n:WithTop ℕ)<firstBadExit B ω ↔ ∀ j ≤ n, ω ∉ B j := by
  classical
  unfold firstBadExit
  split_ifs with h
  · norm_cast
    constructor
    · intro hn j hj
      exact Nat.find_min h (lt_of_le_of_lt hj hn)
    · intro hp
      by_contra hn
      exact hp (Nat.find h) (le_of_not_gt hn) (Nat.find_spec h)
  · simp only [WithTop.natCast_lt_top,true_iff]
    exact fun j _ hj => h ⟨j,hj⟩

theorem first_bad_exit_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (B : ℕ → Set Ω) (hB : ∀ j, MeasurableSet[ℱ j] (B j)) (n : ℕ) :
    MeasurableSet[ℱ n] {ω | (n:WithTop ℕ)<firstBadExit B ω} := by
  have he : {ω | (n:WithTop ℕ)<firstBadExit B ω} = ⋂ j, ⋂ (_ : j ≤ n), (B j)ᶜ := by
    ext ω
    simp only [before_first_bad_exit,Set.mem_iInter,Set.mem_compl_iff,Set.mem_setOf_eq]
  rw [he]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
    (ℱ.mono hj) _ (hB j).compl

theorem retained_increment_causing_exit {Ω : Type*} {d : ℕ}
    (B : ℕ → Set Ω) (Z : ℕ → Ω → Mat d) (ω : Ω) (k : ℕ)
    (hk : firstBadExit B ω=(k+1:ℕ)) :
    retainedMatrices (fun j => {ω | (j:WithTop ℕ)<firstBadExit B ω}) Z k ω=Z k ω := by
  have h : (k:WithTop ℕ)<firstBadExit B ω := by rw [hk]; exact_mod_cast Nat.lt_succ_self k
  exact Set.indicator_of_mem (s := {ω | (k:WithTop ℕ)<firstBadExit B ω}) h (Z k)

theorem rejected_increment_after_exit {Ω : Type*} {d : ℕ}
    (B : ℕ → Set Ω) (Z : ℕ → Ω → Mat d) (ω : Ω) (k : ℕ)
    (hk : firstBadExit B ω=(k:WithTop ℕ)) :
    retainedMatrices (fun j => {ω | (j:WithTop ℕ)<firstBadExit B ω}) Z k ω=0 := by
  have h : ¬ (k:WithTop ℕ)<firstBadExit B ω := by rw [hk]; exact lt_irrefl _
  exact Set.indicator_of_notMem (s := {ω | (k:WithTop ℕ)<firstBadExit B ω}) h (Z k)

theorem euclidean_vector_norm_formula {d : ℕ} (x : Vec d) :
    ‖WithLp.toLp 2 x‖ = Real.sqrt (∑ i, x i^2) := by
  simp [EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs]

noncomputable def closedErrorLevel {Ω : Type*} (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω → ClosedState p q) (T : Mat (p+(q+1))) (r w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ‖WithLp.toLp 2 (T *ᵥ ((closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n).1.1-truth))‖

theorem closed_random_initial_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[ℱ 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable[ℱ 0] (r j))
    (hw : ∀ j, Measurable[ℱ (j+1)] (w j)) (n : ℕ) :
    Measurable[ℱ n] (fun ω => closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) := by
  induction n with
  | zero => exact hs₀
  | succ n ih =>
    exact @measurable_closed_step Ω (ℱ (n+1)) p q truth _ _ _
      (ih.mono (ℱ.mono (Nat.le_succ n)) le_rfl)
      ((hr n).mono (ℱ.mono (Nat.zero_le (n+1))) le_rfl) (hw n)

theorem closed_error_level_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[ℱ 0] s₀) (T : Mat (p+(q+1)))
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable[ℱ 0] (r j))
    (hw : ∀ j, Measurable[ℱ (j+1)] (w j)) (n : ℕ) :
    Measurable[ℱ n] (closedErrorLevel p q truth s₀ T r w n) := by
  have hrun := closed_random_initial_adapted ℱ p q truth s₀ hs₀ r w hr hw n
  have hcoord (i : Fin (p+(q+1))) : Measurable[ℱ n] (fun ω =>
      (T *ᵥ ((closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n).1.1-truth)) i) := by
    change Measurable[ℱ n] (fun ω => ∑ j, T i j *
      ((closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n).1.1 j-truth j))
    exact Finset.measurable_fun_sum Finset.univ (fun j _ =>
      measurable_const.mul (((measurable_pi_apply j).comp hrun.fst.fst).sub measurable_const))
  have hh := Real.continuous_sqrt.measurable.comp
    (Finset.measurable_fun_sum Finset.univ (fun i _ => (hcoord i).pow_const 2))
  change Measurable[ℱ n] (fun ω => ‖WithLp.toLp 2 (T *ᵥ
    ((closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n).1.1-truth))‖)
  simp_rw [euclidean_vector_norm_formula]
  exact hh

theorem closed_parameter_exit_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[ℱ 0] s₀) (T : Mat (p+(q+1)))
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable[ℱ 0] (r j))
    (hw : ∀ j, Measurable[ℱ (j+1)] (w j)) (δ : ℝ) (n : ℕ) :
    MeasurableSet[ℱ n] {ω | (n:WithTop ℕ)<
      firstBadExit (fun j => {ω | δ≤closedErrorLevel p q truth s₀ T r w j ω}) ω} := by
  exact first_bad_exit_predictable ℱ
    (fun j => {ω | δ≤closedErrorLevel p q truth s₀ T r w j ω})
    (fun j => measurableSet_le measurable_const
      (closed_error_level_adapted ℱ p q truth s₀ hs₀ T r w hr hw j)) n

noncomputable def closedParameterExit {Ω : Type*} (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω → ClosedState p q) (T : Mat (p+(q+1))) (r w : ℕ → Ω → ℝ) (δ : ℝ) : Ω → WithTop ℕ :=
  firstBadExit (fun j => {ω | δ≤closedErrorLevel p q truth s₀ T r w j ω})

theorem closed_parameter_stopped_matrix_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {D : ℕ}
    (hTropp : NormalizedMatrixLowerBound μ ℱ D) (Z : ℕ → Ω → Mat D)
    (hZ : ∀ n, StronglyMeasurable[ℱ (n+1)] (Z n)) (K : ℝ) (hK : 0 < K)
    (h0 : ∀ n ω, 0 ≤ Z n ω) (h1 : ∀ n ω, Z n ω ≤ K • (1:Mat D))
    (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[ℱ 0] s₀)
    (T : Mat (p+(q+1))) (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable[ℱ 0] (r j))
    (hw : ∀ j, Measurable[ℱ (j+1)] (w j)) (δ R : ℝ) :
    μ[({ω | ∃ n, ¬ (1-Real.exp (-1)) • (∑ j ∈ Finset.range n,
      {ω | (j:WithTop ℕ)<closedParameterExit p q truth s₀ T r w δ ω}.indicator
        (conditionalMatrix (ℱ j) μ (Z j)) ω)
      -(∑ j ∈ Finset.range n, retainedMatrices
        (fun j => {ω | (j:WithTop ℕ)<closedParameterExit p q truth s₀ T r w δ ω}) Z j ω)
      ≤ (K*R) • (1:Mat D)}.indicator (fun _ => (1:ℝ))) | ℱ 0] ≤ᵐ[μ]
      fun _ => matrixLowerTail D R := by
  exact stopped_retained_matrix_bound μ ℱ hTropp Z hZ K hK h0 h1
    (closedParameterExit p q truth s₀ T r w δ)
    (fun n => closed_parameter_exit_predictable ℱ p q truth s₀ hs₀ T r w hr hw δ n) R

end GramCov
