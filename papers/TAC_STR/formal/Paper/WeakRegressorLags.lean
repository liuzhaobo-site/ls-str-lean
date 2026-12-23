import Paper.SourceWeakNoiseBound
import Paper.B2StableCoordinates

set_option autoImplicit false
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking

noncomputable def weakAppendMatrix (p q k : ℕ) (Ac Bc : ℝ[X]) :
    Matrix (Fin (p+q)) (Fin (k+1)) ℝ:=fun a i=>weakDirectionMatrix p q k Ac Bc (finSumFinEquiv.symm a) i

theorem weak_append_signal_lags (p q k : ℕ) (Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q)
    (Y U : Signal) (n : ℤ) (i : Fin (k+1)) :
    ((weakAppendMatrix p q k Ac Bc)ᵀ*ᵥFin.append
      (fun j : Fin p=>Y (n-(j.val:ℤ)-1)) (fun j : Fin q=>U (n-(j.val:ℤ)))) i=
        (polynomialFilter Bc U-polynomialFilter Ac Y) (n-(i.val:ℤ)) := by
  have hh:=actual_weak_regressor_lags p q k Ac Bc hAc hA hB Y U n i
  simpa only [Matrix.mulVec,Matrix.transpose_apply,dotProduct,Fin.sum_univ_add,Fintype.sum_sum_type,
    weakAppendMatrix,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
    Fin.append_left,Fin.append_right,signalRegressor,Sum.elim_inl,Sum.elim_inr] using hh

theorem negative_causal_filter_zero (P : ℝ[X]) (f : Signal) (hf : ∀j<0,f j=0) (n : ℤ) (hn : n<0) :
    polynomialFilter P f n=0 := by
  rw [polynomial_filter_coefficients]
  apply Finset.sum_eq_zero
  intro j hj
  rw [hf _ (by omega),mul_zero]

theorem causal_shift_filter_series (P : ℝ[X]) (f : Signal) (hf : ∀j<0,f j=0) (n i : ℕ) :
    polynomialFilter P f ((n:ℤ)-(i:ℤ))=
      PowerSeries.coeff n (PowerSeries.X^i*((P : PowerSeries ℝ)*PowerSeries.mk (fun j : ℕ=>f (j:ℤ)))) := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hi : i≤n
  · rw [if_pos hi,←Int.ofNat_sub hi]
    exact zero_prehistory_filter_series P f hf (n-i)
  · rw [if_neg hi]
    exact negative_causal_filter_zero P f hf _ (by omega)

theorem actual_weak_append_noise_series (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-Paper002.Moment.BurstWindow.impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : Paper002.Moment.BurstWindow.impulseInputPolynomial p q truth=D*Bc)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (V : GramCov.RLS.Mat m)
    (e : Coordinates m (k+1)) (w : ℕ→ℝ)
    (hgain : perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S V e) (Fin.natAdd p 0)≠0)
    (N : ℕ) (i : Fin (k+1)) :
    let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S V e)
    ((weakAppendMatrix p (q+1) k Ac Bc)ᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ 0 w N) 0) i=
      PowerSeries.coeff N (PowerSeries.X^i.val*
        (PowerSeries.mk (fun j=>actualWeakCoefficient p (q+1) m k D Ac Bc S V j e)*PowerSeries.mk w)) := by
  dsimp only
  let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S V e)
  let Y:=fixedOutputSignal p q truth θ 0 w
  let U:=fixedInputSignal p q truth θ 0 w
  have hY : ∀j<0,Y j=0:=by
    intro j hj
    cases j with
    | ofNat n=>change (n:ℤ)<0 at hj;omega
    | negSucc n=>rfl
  have hU : ∀j<0,U j=0:=by
    intro j hj
    cases j with
    | ofNat n=>change (n:ℤ)<0 at hj;omega
    | negSucc n=>rfl
  have hp:=fixed_regressor_signal_coordinates p q truth θ 0 w N
  simp only [Pi.zero_apply] at hp
  rw [hp,weak_append_signal_lags p (q+1) k Ac Bc hAc hA hB Y U (N:ℤ) i]
  change polynomialFilter Bc U ((N:ℤ)-(i.val:ℤ))-polynomialFilter Ac Y ((N:ℤ)-(i.val:ℤ))=_
  rw [causal_shift_filter_series Bc U hU,causal_shift_filter_series Ac Y hY,←map_sub,←mul_sub]
  rw [actual_frozen_weak_noise_series p q m k truth D Ac Bc hmodelA hmodelB S V e w hgain]

end GramCov.LocalEnergy
