import Paper.SourceBurstData
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace GramCov.GlobalActual
open Real Matrix Polynomial Paper002 Paper002.Moment
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy Paper002.Moment.BurstWindow
open scoped BigOperators

-- main.tex350–366: genuine finite-prefix coupling includes physical output/input histories, not merely the LS state.
theorem source_actual_finite_signal_history (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s_init : Paper002.ClosedState p q) (r₁ r₂ w₁ w₂ : ℕ→ℝ) (N : ℕ)
    (hr : ∀j≤N,r₁ j=r₂ j) (hw : ∀j≤N,w₁ j=w₂ j) :
    (∀t≤N,Paper002.closedRun p q truth s_init r₁ w₁ t=Paper002.closedRun p q truth s_init r₂ w₂ t) ∧
    (∀t≤N,Paper002.closedTrajectory p q truth s_init r₁ w₁ t=Paper002.closedTrajectory p q truth s_init r₂ w₂ t) ∧
    (∀t : ℤ,t≤(N:ℤ)→actualOutputSignal p q truth s_init r₁ w₁ t=actualOutputSignal p q truth s_init r₂ w₂ t) ∧
    (∀t : ℤ,t≤(N:ℤ)→actualInputSignal p q truth s_init r₁ w₁ t=actualInputSignal p q truth s_init r₂ w₂ t) := by
  have hrun (t : ℕ) (ht : t≤N) : Paper002.closedRun p q truth s_init r₁ w₁ t=Paper002.closedRun p q truth s_init r₂ w₂ t:=by
    apply Paper002.closed_run_prefix
    · exact fun j hj=>hr j (by omega)
    · exact fun j hj=>hw j (by omega)
  have hφ (t : ℕ) (ht : t≤N) : Paper002.closedTrajectory p q truth s_init r₁ w₁ t=Paper002.closedTrajectory p q truth s_init r₂ w₂ t:=by
    change Paper002.closedPhi p q (Paper002.closedRun p q truth s_init r₁ w₁ t) (r₁ t)=_
    rw [hrun t ht,hr t ht]
    rfl
  refine ⟨hrun,hφ,?_,?_⟩
  · intro t ht
    cases t with
    | ofNat t=>
      change (t:ℤ)≤(N:ℤ) at ht
      change Paper002.closedTrajectory p q truth s_init r₁ w₁ t⬝ᵥtruth+w₁ t=_
      rw [hφ t (by omega),hw t (by omega)]
      rfl
    | negSucc t=>rfl
  · intro t ht
    cases t with
    | ofNat t=>
      change (t:ℤ)≤(N:ℤ) at ht
      change Paper002.closedInput p q (Paper002.closedRun p q truth s_init r₁ w₁ t) (r₁ t)=_
      rw [hrun t (by omega),hr t (by omega)]
      rfl
    | negSucc t=>rfl

theorem source_actual_finite_weak_history (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s_init : Paper002.ClosedState p q) (r₁ r₂ w₁ w₂ : ℕ→ℝ) (N : ℕ)
    (hr : ∀j≤N,r₁ j=r₂ j) (hw : ∀j≤N,w₁ j=w₂ j) (Ac Bc : ℝ[X]) :
    ∀t : ℤ,t≤(N:ℤ)→
    (polynomialFilter Bc (actualInputSignal p q truth s_init r₁ w₁)-polynomialFilter Ac (actualOutputSignal p q truth s_init r₁ w₁)) t=
    (polynomialFilter Bc (actualInputSignal p q truth s_init r₂ w₂)-polynomialFilter Ac (actualOutputSignal p q truth s_init r₂ w₂)) t := by
  obtain ⟨_,_,hY,hU⟩:=source_actual_finite_signal_history p q truth s_init r₁ r₂ w₁ w₂ N hr hw
  intro t ht
  simp only [Pi.sub_apply,polynomial_filter_coefficients]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [hU (t-(j:ℤ)) (by omega)]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [hY (t-(j:ℤ)) (by omega)]

-- Only the genuine past of the weak signal is needed to preserve every retained convolution coordinate.
theorem source_finite_preserved_history (q₁ q₂ : ℤ→ℝ) (a : ℤ) (c : ℕ→ℝ) (N : ℕ)
    (hq : ∀t : ℤ,t≤(N:ℤ)→q₁ t=q₂ t) :
    ∀t : ℤ,t≤(N:ℤ)→preservedResponse a q₁ c t=preservedResponse a q₂ c t := by
  intro t ht
  unfold preservedResponse
  apply Finset.sum_congr rfl
  intro j hj
  rw [hq j (by have hh:=Finset.mem_Ico.mp hj;omega)]

theorem source_finite_record_history (m k : ℕ) (P : Fin m→ℝ[X]) (Bc : ℝ[X])
    (cP : Fin m→ℕ→ℝ) (q₁ q₂ : ℤ→ℝ) (a : ℤ) (N : ℕ)
    (hq : ∀t : ℤ,t≤(N:ℤ)→q₁ t=q₂ t) :
    actualRecordState P Bc k a (N:ℤ) q₁ cP=actualRecordState P Bc k a (N:ℤ) q₂ cP := by
  funext i
  cases i with
  | inl i=>
    simp only [actualRecordState,Sum.elim_inl,weakEndState]
    split_ifs
    · exact hq _ (by omega)
    · rfl
  | inr i=>
    rcases i with ⟨i,j⟩
    cases j with
    | inl j=>
      simp only [actualRecordState,Sum.elim_inr,boundaryState]
      split_ifs
      · exact hq _ (by omega)
      · rfl
    | inr j=>exact source_finite_preserved_history q₁ q₂ a (cP i) N hq _ (by omega)

theorem source_linear_noise_finite_history (m : ℕ) (A : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (w₁ w₂ : ℕ→ℝ) (N : ℕ) (hw : ∀j≤N,w₁ j=w₂ j) :
    ∀t≤N,GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w₁ j) t ()=
      GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w₂ j) t () := by
  intro t ht
  rw [linear_noise_prefix,linear_noise_prefix]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hw j (by have hh:=Finset.mem_range.mp hj;omega)]
end GramCov.GlobalActual
