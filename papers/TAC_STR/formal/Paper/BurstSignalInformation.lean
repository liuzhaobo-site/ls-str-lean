import Paper.BurstInformationIncrement
import Paper.BurstPlantSignals
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure

-- latex/main.tex:1006-1011. LS updates are retained under controller switching; the exact information identity does not depend on the controller.
theorem signal_information_window_quadratic {d m : ℕ} (φ : ℕ → Vec d)
    (Γ : Matrix (Fin d) (Fin m) ℝ) (A₀ : Mat d) (N t : ℕ) (x : Vec m) :
    x ⬝ᵥ((Γᵀ*(information A₀ φ (N+t)-information A₀ φ N)*Γ)*ᵥx)=
      ∑ n∈Finset.range t,((Γᵀ*ᵥφ (N+n)) ⬝ᵥx)^2 := by
  rw [GramCov.LocalEnergy.rectangular_congruence_pairing,Matrix.sub_mulVec,dotProduct_sub,
    information_quadratic,information_quadratic,Finset.sum_range_add]
  simp_rw [rectangular_signal_pairing Γ]
  ring

theorem actual_observed_signal_regressor (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) :
    physicalSignalRegressor p q (observedOutputSignal p q truth s₀ r w) (observedInputSignal p q truth s₀ r w)=
      closedTrajectory p q truth s₀ r w := by
  funext n
  exact (observed_regressor_signal_coordinates p q truth s₀ r w n).symm

theorem actual_observed_plant_equation (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) :
    ∀ n : ℕ,polynomialFilter (1-impulseOutputPolynomial p q truth) (observedOutputSignal p q truth s₀ r w) (n:ℤ)=
      polynomialFilter (impulseInputPolynomial p q truth) (observedInputSignal p q truth s₀ r w) (n:ℤ)+w n := by
  intro n
  have hh:=observed_residual_zero_nonnegative p q truth s₀ r w n
  change polynomialFilter (1-impulseOutputPolynomial p q truth) (observedOutputSignal p q truth s₀ r w) (n:ℤ)-
    polynomialFilter (impulseInputPolynomial p q truth) (observedInputSignal p q truth s₀ r w) (n:ℤ)-w n=0 at hh
  linarith
end Paper002.Moment.BurstWindow
