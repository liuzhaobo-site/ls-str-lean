import Paper.BurstKernelFutureProbability
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure

noncomputable def physicalSignalRegressor (p q : ℕ) (Y U : ℤ → ℝ) (n : ℕ) : Vec (p+(q+1)):=
  Fin.append (fun i : Fin p=>Y ((n:ℤ)-(i.val:ℤ)-1)) (fun j : Fin (q+1)=>U ((n:ℤ)-(j.val:ℤ)))

-- latex/main.tex:278-296,1006-1011. This is the original plant regressor for an arbitrary controller.
theorem plant_regressor_filter_pairing (p q : ℕ) (v : Vec (p+(q+1))) (Y U : ℤ → ℝ) (n : ℕ) :
    physicalSignalRegressor p q Y U n ⬝ᵥv=
      (polynomialFilter (impulseOutputPolynomial p q v) Y+polynomialFilter (impulseInputPolynomial p q v) U) (n:ℤ) := by
  rw [Pi.add_apply,output_polynomial_ofFn,input_polynomial_ofFn,polynomial_filter_composition,
    polynomial_filter_X,polynomial_filter_ofFn,polynomial_filter_ofFn,physicalSignalRegressor,dotProduct,Fin.sum_univ_add]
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

theorem plant_kernel_finite_filter (p q : ℕ) (truth v : Vec (p+(q+1)))
    (hker : ∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥv=0)
    (Y U : ℤ → ℝ) (w : ℕ → ℝ)
    (hplant : ∀ n : ℕ,polynomialFilter (1-impulseOutputPolynomial p q truth) Y (n:ℤ)=
      polynomialFilter (impulseInputPolynomial p q truth) U (n:ℤ)+w n) (n : ℕ) :
    (∑ j : Fin (q+1),truth (Fin.natAdd p j)*(physicalSignalRegressor p q Y U (n+q-j.val) ⬝ᵥv))=
      -(∑ j : Fin (q+1),v (Fin.natAdd p j)*w (n+q-j.val)) := by
  let A:=1-impulseOutputPolynomial p q truth
  let B:=impulseInputPolynomial p q truth
  let O:=impulseOutputPolynomial p q v
  let I:=impulseInputPolynomial p q v
  let W:=actualNoiseSignal w
  let f:=polynomialFilter O Y+polynomialFilter I U
  let R:=polynomialFilter A Y-polynomialFilter B U-W
  have hN : A*I+B*O=0:=(actual_finite_kernel_iff_numerator_zero p q truth v).mp hker
  have hR (k : ℕ) : R (k:ℤ)=0:=by
    have hh:=hplant k
    change polynomialFilter A Y (k:ℤ)=polynomialFilter B U (k:ℤ)+W (k:ℤ) at hh
    change polynomialFilter A Y (k:ℤ)-polynomialFilter B U (k:ℤ)-W (k:ℤ)=0
    linarith
  have hf (k : ℕ) : f (k:ℤ)=physicalSignalRegressor p q Y U k ⬝ᵥv:=
    (plant_regressor_filter_pairing p q v Y U k).symm
  have hs (j : Fin (q+1)) : ((n+q:ℕ):ℤ)-(j.val:ℤ)=((n+q-j.val:ℕ):ℤ):=by omega
  have hh:=congrFun (kernel_filter_elimination A B O I hN Y U W) ((n+q:ℕ):ℤ)
  change polynomialFilter B f ((n+q:ℕ):ℤ)= -polynomialFilter I W ((n+q:ℕ):ℤ)-polynomialFilter I R ((n+q:ℕ):ℤ) at hh
  dsimp only [B,I] at hh
  simp only [input_polynomial_ofFn,polynomial_filter_ofFn] at hh
  simp_rw [hs,hf,hR] at hh
  simpa only [mul_zero,Finset.sum_const_zero,sub_zero,actualNoiseSignal] using hh
end Paper002.Moment.BurstWindow
