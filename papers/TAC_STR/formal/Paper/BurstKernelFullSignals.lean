import Paper.BurstKernelClaim
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure

noncomputable def observedOutputSignal (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) (t : ℤ) : ℝ:=if -(p:ℤ)≤t then actualOutputSignal p q truth s₀ r w t else 0
noncomputable def observedInputSignal (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) (t : ℤ) : ℝ:=if -(q:ℤ)≤t then actualInputSignal p q truth s₀ r w t else 0

-- Only the original finite p/q histories are retained; no artificial infinite prehistory is assumed.
theorem observed_regressor_signal_coordinates (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) (n : ℕ) :
    closedTrajectory p q truth s₀ r w n=Fin.append
      (fun i : Fin p=>observedOutputSignal p q truth s₀ r w ((n:ℤ)-(i.val:ℤ)-1))
      (fun j : Fin (q+1)=>observedInputSignal p q truth s₀ r w ((n:ℤ)-(j.val:ℤ))) := by
  rw [actual_regressor_signal_coordinates]
  ext j
  induction j using Fin.addCases with
  | left i=>
    simp only [Fin.append_left,observedOutputSignal,if_pos (show -(p:ℤ)≤(n:ℤ)-(i.val:ℤ)-1 by have hh:=i.isLt;omega)]
  | right j=>
    simp only [Fin.append_right,observedInputSignal,if_pos (show -(q:ℤ)≤(n:ℤ)-(j.val:ℤ) by have hh:=j.isLt;omega)]

theorem observed_projection_filter_pairing (p q : ℕ) (truth v : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) (n : ℕ) :
    closedTrajectory p q truth s₀ r w n ⬝ᵥv=
      (polynomialFilter (impulseOutputPolynomial p q v) (observedOutputSignal p q truth s₀ r w)+
        polynomialFilter (impulseInputPolynomial p q v) (observedInputSignal p q truth s₀ r w)) (n:ℤ) := by
  rw [Pi.add_apply,output_polynomial_ofFn,input_polynomial_ofFn,polynomial_filter_composition,
    polynomial_filter_X,polynomial_filter_ofFn,polynomial_filter_ofFn,
    observed_regressor_signal_coordinates,dotProduct,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have he : (n:ℤ)-(i.val:ℤ)-1=(n:ℤ)-1-(i.val:ℤ):=by ring
    rw [he]
    ring
  · apply Finset.sum_congr rfl
    intro j hj
    ring

noncomputable def observedPlantResidual (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) : ℤ → ℝ:=
  polynomialFilter (1-impulseOutputPolynomial p q truth) (observedOutputSignal p q truth s₀ r w)-
    polynomialFilter (impulseInputPolynomial p q truth) (observedInputSignal p q truth s₀ r w)-actualNoiseSignal w

noncomputable def observedKernelResponse (p q : ℕ) (truth v : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) : ℤ → ℝ:=
  polynomialFilter (impulseOutputPolynomial p q v) (observedOutputSignal p q truth s₀ r w)+
    polynomialFilter (impulseInputPolynomial p q v) (observedInputSignal p q truth s₀ r w)

theorem observed_residual_zero_nonnegative (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) (n : ℕ) : observedPlantResidual p q truth s₀ r w (n:ℤ)=0 := by
  have hp:=observed_projection_filter_pairing p q truth truth s₀ r w n
  have hY : observedOutputSignal p q truth s₀ r w (n:ℤ)=closedTrajectory p q truth s₀ r w n ⬝ᵥtruth+w n:=by
    simp only [observedOutputSignal,if_pos (show -(p:ℤ)≤(n:ℤ) by omega),actualOutputSignal]
  simp only [observedPlantResidual,map_sub,map_one,LinearMap.sub_apply,Module.End.one_apply,Pi.sub_apply,actualNoiseSignal,hY,Pi.add_apply] at *
  linarith

theorem observed_kernel_filter_identity (p q : ℕ) (truth v : Vec (p+(q+1)))
    (hker : ∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥv=0)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) :
    polynomialFilter (impulseInputPolynomial p q truth) (observedKernelResponse p q truth v s₀ r w)=
      polynomialFilter (-(impulseInputPolynomial p q v))
        (actualNoiseSignal w+observedPlantResidual p q truth s₀ r w) := by
  have hn:=(actual_finite_kernel_iff_numerator_zero p q truth v).mp hker
  have hh:=kernel_filter_elimination (1-impulseOutputPolynomial p q truth) (impulseInputPolynomial p q truth)
    (impulseOutputPolynomial p q v) (impulseInputPolynomial p q v) hn
    (observedOutputSignal p q truth s₀ r w) (observedInputSignal p q truth s₀ r w) (actualNoiseSignal w)
  simpa only [observedKernelResponse,observedPlantResidual,map_neg,LinearMap.neg_apply,LinearMap.map_add,neg_add] using hh

end Paper002.Moment.BurstWindow
