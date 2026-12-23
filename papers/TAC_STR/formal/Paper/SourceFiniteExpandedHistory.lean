import Paper.SourceFiniteSignalHistory
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace GramCov.GlobalActual
open Real Matrix Polynomial Paper002 Paper002.Moment
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy Paper002.Moment.BurstWindow
open scoped BigOperators

-- main.tex350–366: finite coupling preserves the actual kernel boundary, including every retained lag.
theorem source_kernel_state_finite_history (p q a : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s_init : Paper002.ClosedState p q)
    (r₁ r₂ w₁ w₂ : ℕ→ℝ) (N : ℕ) (hN : q≤N)
    (hr : ∀j≤N,r₁ j=r₂ j) (hw : ∀j≤N,w₁ j=w₂ j) :
    actualFullKernelState p q a truth V s_init r₁ w₁ N=actualFullKernelState p q a truth V s_init r₂ w₂ N := by
  rw [actual_full_kernel_state_late p q a truth V s_init r₁ w₁ N hN,
    actual_full_kernel_state_late p q a truth V s_init r₂ w₂ N hN]
  have hφ:=(source_actual_finite_signal_history p q truth s_init r₁ r₂ w₁ w₂ N hr hw).2.1
  have hdeg (v : Paper002.Vec (p+(q+1))) : (impulseInputPolynomial p q v).natDegree≤q:=by
    rw [input_polynomial_ofFn]
    have hh:=Polynomial.ofFn_natDegree_lt (show 1≤q+1 by omega) (fun j : Fin (q+1)=>v (Fin.natAdd p j))
    omega
  funext i
  rcases i with ⟨i,j⟩
  cases j with
  | inl j=>
    have hj : j.val<N:=lt_of_lt_of_le (by simpa only [Polynomial.natDegree_neg] using j.isLt) ((hdeg (fun t=>V t i)).trans hN)
    have he : (N:ℤ)-(j.val:ℤ)-1=((N-j.val-1:ℕ):ℤ):=by omega
    change actualNoiseSignal w₁ ((N:ℤ)-(j.val:ℤ)-1)=actualNoiseSignal w₂ ((N:ℤ)-(j.val:ℤ)-1)
    rw [he]
    exact hw _ (by omega)
  | inr j=>
    have hj : j.val<N:=lt_of_lt_of_le j.isLt ((hdeg truth).trans hN)
    have he : (N:ℤ)-(j.val:ℤ)-1=((N-j.val-1:ℕ):ℤ):=by omega
    change causalSignal (fun n=>Paper002.closedTrajectory p q truth s_init r₁ w₁ n⬝ᵥ(fun t=>V t i)) ((N:ℤ)-(j.val:ℤ)-1)=_
    rw [he]
    simp only [actualKernelBoundaryState,boundaryState,causalSignal,Int.natCast_nonneg,if_true,Int.toNat_natCast]
    rw [hφ _ (by omega)]
    simp only [he,Int.natCast_nonneg,if_true,Int.toNat_natCast]

-- The original physical histories, weak history, retained fixed-filter state and true noise state all survive the same finite coupling.
theorem source_full_state_finite_history (p q m k a : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (P : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ)
    (A : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s_init : Paper002.ClosedState p q)
    (r₁ r₂ w₁ w₂ : ℕ→ℝ) (N : ℕ) (hN : q≤N)
    (hr : ∀j≤N,r₁ j=r₂ j) (hw : ∀j≤N,w₁ j=w₂ j) :
    actualFullExpandedState p q m k a truth Ac Bc P cP A c V s_init r₁ w₁ N=
      actualFullExpandedState p q m k a truth Ac Bc P cP A c V s_init r₂ w₂ N := by
  rw [actual_full_expanded_state_late p q m k a truth Ac Bc P cP A c V s_init r₁ w₁ N hN,
    actual_full_expanded_state_late p q m k a truth Ac Bc P cP A c V s_init r₂ w₂ N hN]
  have hrun:=(source_actual_finite_signal_history p q truth s_init r₁ r₂ w₁ w₂ N hr hw).1 N le_rfl
  have hq:=source_actual_finite_weak_history p q truth s_init r₁ r₂ w₁ w₂ N hr hw Ac Bc
  have hrecord:=source_finite_record_history m k P Bc cP _ _ (-(k:ℤ)) N hq
  have hz:=source_linear_noise_finite_history m A c w₁ w₂ N hw N le_rfl
  have hk:=source_kernel_state_finite_history p q a truth V s_init r₁ r₂ w₁ w₂ N hN hr hw
  rw [actual_full_kernel_state_late p q a truth V s_init r₁ w₁ N hN,
    actual_full_kernel_state_late p q a truth V s_init r₂ w₂ N hN] at hk
  funext i
  rcases i with (i|i)
  · rcases i with (i|i)
    · change (Paper002.closedRun p q truth s_init r₁ w₁ N).2.1 i=(Paper002.closedRun p q truth s_init r₂ w₂ N).2.1 i
      rw [hrun]
    · change (Paper002.closedRun p q truth s_init r₁ w₁ N).2.2 i=(Paper002.closedRun p q truth s_init r₂ w₂ N).2.2 i
      rw [hrun]
  · rcases i with (i|i)
    · exact congrFun hrecord i
    · rcases i with (i|i)
      · exact congrFun hz i
      · exact congrFun hk i
end GramCov.GlobalActual
