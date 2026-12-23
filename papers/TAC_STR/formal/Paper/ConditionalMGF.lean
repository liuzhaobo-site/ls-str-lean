import Paper.MatrixIntegrability
import Paper.ConditionalMatrixOrder

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory Filter
open scoped GramCov MatrixOrder Matrix.Norms.Operator ProbabilityTheory

theorem normalized_conditional_log_mgf {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {d : ℕ} (Z : Ω → Mat d) (hZ : Measurable Z)
    (h0 : ∀ ω, 0 ≤ Z ω) (h1 : ∀ ω, Z ω ≤ 1) (θ : ℝ) (hθ : 0 < θ) :
    ∀ᵐ ω ∂μ, CFC.log (conditionalMatrix m μ (fun ω => NormedSpace.exp ℝ (-θ • Z ω)) ω) ≤
      -((1-Real.exp (-θ)) • conditionalMatrix m μ Z ω) := by
  have hZi (i j : Fin d) := normalized_matrix_entries_integrable μ Z hZ h0 h1 i j
  have hEi (i j : Fin d) := normalized_matrix_exponential_integrable μ Z hZ h0 h1 θ hθ.le i j
  have hlo := conditional_matrix_mono m μ (fun _ => Real.exp (-θ) • (1:Mat d))
    (fun ω => NormedSpace.exp ℝ (-θ • Z ω)) (fun _ _ => integrable_const _) hEi
    (Eventually.of_forall fun ω => by
      dsimp only
      rw [← matrix_exp_scaled_cfc (Z ω) (h0 ω).posSemidef.isHermitian θ]
      exact normalized_matrix_exp_lower (Z ω) (h0 ω) (h1 ω) θ hθ.le)
  have hhi := conditional_matrix_mono m μ (fun ω => NormedSpace.exp ℝ (-θ • Z ω))
    (fun ω => 1-(1-Real.exp (-θ)) • Z ω) hEi
    (fun i j => (integrable_const ((1:Mat d) i j)).sub ((hZi i j).const_mul (1-Real.exp (-θ))))
    (Eventually.of_forall fun ω => by
      dsimp only
      rw [← matrix_exp_scaled_cfc (Z ω) (h0 ω).posSemidef.isHermitian θ]
      exact normalized_matrix_exp_chord (Z ω) (h0 ω) (h1 ω) θ)
  have haff := conditional_matrix_affine m μ hm Z hZi (1-Real.exp (-θ))
  have hc (ω : Ω) : conditionalMatrix m μ (fun _ => Real.exp (-θ) • (1:Mat d)) ω =
      Real.exp (-θ) • (1:Mat d) := by
    ext i j
    exact congrFun (condExp_const hm ((Real.exp (-θ) • (1:Mat d)) i j)) ω
  filter_upwards [hlo,hhi,haff] with ω hlo hhi haff
  apply matrix_log_mgf_of_chord _ _ (1-Real.exp (-θ)) (Real.exp (-θ)) (Real.exp_pos (-θ))
  · rwa [hc] at hlo
  · rwa [haff] at hhi

end GramCov
