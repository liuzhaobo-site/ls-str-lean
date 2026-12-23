import Paper.SourceAnnihilatorCoordinates
import Paper.SourceActualStrongUpper
set_option autoImplicit false
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
namespace GramCov.LocalEnergy

theorem source_annihilator_parameter_map_compatibility (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m) :
    sourceAnnihilatorParameterMap p q m k Ac Bc S W=GramCov.RecordMeasure.sourceFiniteParameterMap p (q+1) m k Ac Bc S W := by
  rfl

theorem source_causal_reference_compatibility (r : ℕ→ℝ) : natInnovationSignal r=GramCov.RecordMeasure.causalSignal r := by
  rfl
end GramCov.LocalEnergy
