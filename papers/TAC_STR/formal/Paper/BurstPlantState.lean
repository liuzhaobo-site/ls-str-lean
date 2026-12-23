import Paper.BurstPlantSignals
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure

noncomputable def physicalPlantResidual (p q : ℕ) (truth : Vec (p+(q+1))) (Y U : ℤ → ℝ)
    (w : ℕ → ℝ) : ℤ → ℝ:=
  polynomialFilter (1-impulseOutputPolynomial p q truth) Y-
    polynomialFilter (impulseInputPolynomial p q truth) U-actualNoiseSignal w

noncomputable def physicalKernelResponse (p q : ℕ) (truth v : Vec (p+(q+1))) (Y U : ℤ → ℝ)
    (w : ℕ → ℝ) : ℤ → ℝ:=
  polynomialFilter (impulseOutputPolynomial p q v) Y+
    polynomialFilter (impulseInputPolynomial p q v) U

theorem physical_residual_zero_nonnegative (p q : ℕ) (truth : Vec (p+(q+1)))
    (Y U : ℤ → ℝ) (w : ℕ → ℝ)
    (hplant : ∀ n : ℕ,polynomialFilter (1-impulseOutputPolynomial p q truth) Y (n:ℤ)=
      polynomialFilter (impulseInputPolynomial p q truth) U (n:ℤ)+w n) (n : ℕ) :
    physicalPlantResidual p q truth Y U w (n:ℤ)=0 := by
  have hh:=hplant n
  change polynomialFilter (1-impulseOutputPolynomial p q truth) Y (n:ℤ)-
    polynomialFilter (impulseInputPolynomial p q truth) U (n:ℤ)-w n=0
  linarith

theorem physical_kernel_filter_identity (p q : ℕ) (truth v : Vec (p+(q+1)))
    (hker : ∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥv=0)
    (Y U : ℤ → ℝ) (w : ℕ → ℝ) :
    polynomialFilter (impulseInputPolynomial p q truth) (physicalKernelResponse p q truth v Y U w)=
      polynomialFilter (-(impulseInputPolynomial p q v))
        (actualNoiseSignal w+physicalPlantResidual p q truth Y U w) := by
  have hn:=(actual_finite_kernel_iff_numerator_zero p q truth v).mp hker
  have hh:=kernel_filter_elimination (1-impulseOutputPolynomial p q truth) (impulseInputPolynomial p q truth)
    (impulseOutputPolynomial p q v) (impulseInputPolynomial p q v) hn
    Y U (actualNoiseSignal w)
  simpa only [physicalKernelResponse,physicalPlantResidual,map_neg,LinearMap.neg_apply,LinearMap.map_add,neg_add] using hh


noncomputable def plantKernelBoundaryState (p q a : ℕ) (truth : Vec (p+(q+1)))
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (Y U : ℤ → ℝ) (w : ℕ → ℝ) (N : ℕ) :
    KernelBoundaryIndex p q a truth V → ℝ:=fun j=>
  boundaryState (-(impulseInputPolynomial p q (fun b=>V b j.1))) (impulseInputPolynomial p q truth)
    (actualNoiseSignal w+physicalPlantResidual p q truth Y U w)
    (physicalKernelResponse p q truth (fun b=>V b j.1) Y U w) (N:ℤ) j.2

theorem actual_full_kernel_state_as_plant (p q a : ℕ) (truth : Vec (p+(q+1)))
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    actualFullKernelState p q a truth V s₀ r w N=
      plantKernelBoundaryState p q a truth V (observedOutputSignal p q truth s₀ r w)
        (observedInputSignal p q truth s₀ r w) w N := by
  rfl

end Paper002.Moment.BurstWindow
