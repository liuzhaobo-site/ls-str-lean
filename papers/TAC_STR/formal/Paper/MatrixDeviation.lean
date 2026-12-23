import Paper.MatrixIntegrability
import Paper.TroppStopping

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory Filter
open scoped GramCov MatrixOrder Matrix.Norms.Operator ProbabilityTheory Topology

theorem matrix_nonnegative_closed {d : ℕ} : IsClosed {A : Mat d | 0 ≤ A} := by
  have he : {A : Mat d | 0 ≤ A} = {A : Mat d | Aᴴ=A} ∩
      ⋂ x : Vec d, {A : Mat d | 0 ≤ x ⬝ᵥ (A *ᵥ x)} := by
    ext A
    simp only [Matrix.nonneg_iff_posSemidef,Matrix.PosSemidef,Matrix.IsHermitian,
      Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq,star_trivial]
  rw [he]
  apply IsClosed.inter
  · apply isClosed_eq <;> fun_prop
  · apply isClosed_iInter
    intro x
    apply isClosed_le
    · fun_prop
    · unfold Matrix.mulVec dotProduct
      fun_prop

theorem matrix_order_closed {d : ℕ} (B : Mat d) : IsClosed {A : Mat d | A ≤ B} := by
  have hh := matrix_nonnegative_closed (d := d) |>.preimage
    (show Continuous (fun A : Mat d => B-A) by fun_prop)
  convert hh using 1
  ext A
  simp [Matrix.le_iff]

theorem matrix_order_failure_measurable {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (A : Ω → Mat d) (hA : Measurable A) (B : Mat d) :
    MeasurableSet {ω | ¬ A ω ≤ B} := by
  exact ((matrix_order_closed B).measurableSet.preimage hA).compl

theorem trace_exponential_nonnegative {d : ℕ} (A : Mat d) (hA : A.IsHermitian) :
    0 ≤ Matrix.trace (NormedSpace.exp ℝ A) := by
  exact (IsSelfAdjoint.exp_nonneg (𝕜 := ℝ) hA).posSemidef.trace_nonneg

-- Actual matrix order event -> the proved all-time conditional stopping bound.
theorem matrix_deviation_of_trace_supermartingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) {d : ℕ}
    (A : ℕ → Ω → Mat d) (hA : ∀ n, Measurable (A n))
    (hH : ∀ n ω, (A n ω).IsHermitian) (h0 : ∀ ω, A 0 ω=0)
    (hS : Supermartingale (fun n ω => Matrix.trace (NormedSpace.exp ℝ (A n ω))) ℱ μ)
    (R : ℝ) :
    μ[({ω | ∃ n, ¬ A n ω ≤ R • (1:Mat d)}.indicator (fun _ => (1:ℝ))) | ℱ 0] ≤ᵐ[μ]
      fun _ => (d:ℝ)*Real.exp (-R) := by
  have hh := certified_time_uniform_conditional_bound μ ℱ
    (fun n ω => Matrix.trace (NormedSpace.exp ℝ (A n ω))) hS
    (fun n ω => trace_exponential_nonnegative _ (hH n ω)) d R
    (by funext ω; simp [h0 ω])
    (fun n => {ω | ¬ A n ω ≤ R • (1:Mat d)})
    (fun n => matrix_order_failure_measurable (A n) (hA n) _)
    (fun n ω hn => matrix_exponential_crossing_certificate _ (hH n ω) R hn)
  simpa only [Set.iUnion_setOf,Set.mem_setOf_eq] using hh

end GramCov
