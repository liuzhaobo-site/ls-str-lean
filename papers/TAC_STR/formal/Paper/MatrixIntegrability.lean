import Paper.MatrixCalculus
import Paper.ConditionalGram
import Paper.ClosedLoop

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory Filter
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory

-- Reuse the project's canonical finite-product matrix Borel space from ClosedLoop.

theorem matrix_interval_entry_bound {d : ℕ} (A : Mat d) (hA : 0 ≤ A) (hI : A ≤ 1)
    (i j : Fin d) : ‖A i j‖ ≤ 1 := by
  classical
  have he (B : Mat d) (u v : Fin d) :
      (Pi.single u (1:ℝ)) ⬝ᵥ (B *ᵥ Pi.single v (1:ℝ)) = B u v := by
    simp
  have hd (u : Fin d) : A u u ≤ 1 := by
    have hh := (Matrix.le_iff.mp hI).2 (Pi.single u (1:ℝ))
    simp only [star_trivial,he,Matrix.sub_apply,Matrix.one_apply_eq] at hh
    linarith
  have hp := hA.posSemidef.2 (Pi.single i (1:ℝ)+Pi.single j (1:ℝ))
  have hm := hA.posSemidef.2 (Pi.single i (1:ℝ)-Pi.single j (1:ℝ))
  simp only [star_trivial,Matrix.mulVec_add,Matrix.mulVec_sub,dotProduct_add,dotProduct_sub,add_dotProduct,sub_dotProduct,he] at hp hm
  have hs : A j i = A i j := by
    simpa only [conjTranspose_apply,star_trivial] using congrArg (fun B : Mat d => B i j) hA.posSemidef.1
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [hd i,hd j]

theorem normalized_matrix_entries_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ} (Z : Ω → Mat d) (hZ : Measurable Z)
    (h0 : ∀ ω, 0 ≤ Z ω) (h1 : ∀ ω, Z ω ≤ 1) (i j : Fin d) :
    Integrable (fun ω => Z ω i j) μ := by
  apply Integrable.of_bound (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hZ)).aestronglyMeasurable) 1
  exact Eventually.of_forall fun ω => matrix_interval_entry_bound (Z ω) (h0 ω) (h1 ω) i j

theorem normalized_matrix_exponential_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ} (Z : Ω → Mat d) (hZ : Measurable Z)
    (h0 : ∀ ω, 0 ≤ Z ω) (h1 : ∀ ω, Z ω ≤ 1) (θ : ℝ) (hθ : 0 ≤ θ) (i j : Fin d) :
    Integrable (fun ω => NormedSpace.exp ℝ (-θ • Z ω) i j) μ := by
  apply normalized_matrix_entries_integrable μ (fun ω => NormedSpace.exp ℝ (-θ • Z ω))
  · exact ((NormedSpace.exp_continuous (𝕂 := ℝ)).comp (continuous_const_smul (-θ))).measurable.comp hZ
  · intro ω
    rw [← matrix_exp_scaled_cfc (Z ω) (h0 ω).posSemidef.isHermitian θ]
    exact cfc_nonneg (fun _ _ => (Real.exp_pos _).le)
  · intro ω
    rw [← matrix_exp_scaled_cfc (Z ω) (h0 ω).posSemidef.isHermitian θ]
    apply cfc_le_one
    intro x hx
    apply Real.exp_le_one_iff.mpr
    have hx0 := (normalized_matrix_spectrum (Z ω) (h0 ω) (h1 ω) hx).1
    nlinarith

end GramCov
