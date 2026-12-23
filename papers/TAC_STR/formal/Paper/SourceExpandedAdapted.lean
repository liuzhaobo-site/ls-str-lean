import Paper.SourceRecordAdapted
import Paper.BurstKernelFullState
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace GramCov.GlobalActual
open MeasureTheory Polynomial Matrix
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy
open Paper002.Moment.BurstWindow
open scoped BigOperators

-- main.tex325–329,366: retained input/filter history is known at the actual endpoint.
theorem source_preserved_response_past_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (a : ℤ) (cP : ℕ→ℝ) (N : ℕ)
    (t : ℤ) (ht : t≤(N:ℤ)) :
    Measurable[F N] (fun ω=>preservedResponse a
      (polynomialFilter Bc (actualInputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))-
        polynomialFilter Ac (actualOutputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))) cP t) := by
  unfold preservedResponse
  apply Finset.measurable_fun_sum
  intro j hj
  exact (source_original_weak_signal_adapted F p q truth s₀ hs r w hr hw Ac Bc hAc N j
    (by have hh:=Finset.mem_Ico.mp hj;omega)).mul_const _

-- The full original record is measurable, including lags before the restart; no new history is substituted.
theorem source_actual_record_state_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (P : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ) (N : ℕ) :
    Measurable[F N] (fun ω=>actualRecordState P Bc k (-(k:ℤ)) (N:ℤ)
      (polynomialFilter Bc (actualInputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))-
        polynomialFilter Ac (actualOutputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))) cP) := by
  apply @measurable_pi_lambda Ω (ActualRecordStateIndex P Bc k) (fun _=>ℝ) (F N)
  intro i
  cases i with
  | inl i=>
    simp only [actualRecordState,Sum.elim_inl,weakEndState]
    split_ifs
    · exact source_original_weak_signal_adapted F p q truth s₀ hs r w hr hw Ac Bc hAc N _ (by omega)
    · exact measurable_const
  | inr i=>
    rcases i with ⟨i,j⟩
    cases j with
    | inl j=>
      simp only [actualRecordState,Sum.elim_inr,boundaryState]
      split_ifs
      · exact source_original_weak_signal_adapted F p q truth s₀ hs r w hr hw Ac Bc hAc N _ (by omega)
      · exact measurable_const
    | inr j=>
      exact source_preserved_response_past_adapted F p q truth s₀ hs r w hr hw Ac Bc hAc _ (cP i) N _ (by omega)

-- Burst endpoints lie beyond q, so every kernel-filter coordinate is an actual past innovation or regressor.
theorem source_actual_kernel_state_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q a : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (N : ℕ) (hN : q≤N) :
    Measurable[F N] (fun ω=>actualKernelBoundaryState p q a truth V (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N) := by
  have hdeg (v : Paper002.Vec (p+(q+1))) : (impulseInputPolynomial p q v).natDegree≤q:=by
    rw [input_polynomial_ofFn]
    have hh:=Polynomial.ofFn_natDegree_lt (show 1≤q+1 by omega) (fun j : Fin (q+1)=>v (Fin.natAdd p j))
    omega
  apply @measurable_pi_lambda Ω (KernelBoundaryIndex p q a truth V) (fun _=>ℝ) (F N)
  rintro ⟨i,j⟩
  cases j with
  | inl j=>
    have hj : j.val<N:=lt_of_lt_of_le (by simpa only [Polynomial.natDegree_neg] using j.isLt) ((hdeg (fun t=>V t i)).trans hN)
    have he : (N:ℤ)-(j.val:ℤ)-1=((N-j.val-1:ℕ):ℤ):=by omega
    change Measurable[F N] (fun ω=>actualNoiseSignal (fun n=>w n ω) ((N:ℤ)-(j.val:ℤ)-1))
    rw [he]
    exact (hw (N-j.val-1)).mono (F.mono (by omega)) le_rfl
  | inr j=>
    have hj : j.val<N:=lt_of_lt_of_le j.isLt ((hdeg truth).trans hN)
    have he : (N:ℤ)-(j.val:ℤ)-1=((N-j.val-1:ℕ):ℤ):=by omega
    change Measurable[F N] (fun ω=>causalSignal (fun n=>Paper002.closedTrajectory p q truth (s₀ ω)
      (fun j=>r j ω) (fun j=>w j ω) n ⬝ᵥ(fun t=>V t i)) ((N:ℤ)-(j.val:ℤ)-1))
    rw [he]
    simp only [causalSignal,Int.natCast_nonneg,if_true,Int.toNat_natCast]
    have hrun:=source_closed_run_adapted F p q truth s₀ hs r w hr hw (N-j.val-1)
    have hφ:=@Paper002.measurable_closed_phi Ω (F (N-j.val-1)) p q _ _ hrun
      ((hr (N-j.val-1)).mono (F.mono (Nat.zero_le _)) le_rfl)
    exact (@Paper002.measurable_dot_product Ω (F (N-j.val-1)) _ _ _ hφ measurable_const).mono
      (F.mono (by omega)) le_rfl

-- main.tex325–329 and366: the complete same retained state a_(n+d), rather than a surrogate bound, is F_(n+d) known.
theorem source_actual_full_state_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q m k a : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (P : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ)
    (A : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (N : ℕ) (hN : q≤N) :
    Measurable[F N] (fun ω=>actualFullExpandedState p q m k a truth Ac Bc P cP A c V
      (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N) := by
  have hrecord:=source_actual_record_state_adapted F p q m k truth s₀ hs r w hr hw Ac Bc hAc P cP N
  have hz:=source_original_noise_state_adapted F m A c w hw N
  have hkernel:=source_actual_kernel_state_adapted F p q a truth s₀ hs r w hr hw V N hN
  have hrun:=source_closed_run_adapted F p q truth s₀ hs r w hr hw N
  have hcoord : Measurable[F N] (fun ω=>actualExpandedState p q m k a truth Ac Bc P cP A c V
      (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N):=by
    apply @measurable_pi_lambda Ω (ExpandedStateIndex p q m k a truth P Bc V) (fun _=>ℝ) (F N)
    intro i
    rcases i with (i|i)
    · rcases i with (i|i)
      · exact (measurable_pi_apply i.val).comp hrun.snd.fst
      · exact (measurable_pi_apply i.val).comp hrun.snd.snd
    · rcases i with (i|i)
      · exact (measurable_pi_apply i).comp hrecord
      · rcases i with (i|i)
        · exact (measurable_pi_apply i).comp hz
        · exact (measurable_pi_apply i).comp hkernel
  convert hcoord using 1
  funext ω
  exact actual_full_expanded_state_late p q m k a truth Ac Bc P cP A c V (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N hN
end GramCov.GlobalActual
