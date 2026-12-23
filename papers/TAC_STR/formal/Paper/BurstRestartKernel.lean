import Paper.BurstVaryingKernel
import Paper.BurstRecordExtraState
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FrozenTracking
open GramCov.SourceWeak GramCov.RecordMeasure Paper002.Moment.BurstWindow

def translateSignal (a : ℤ) (f : Signal) : Signal:=fun t=>f (a+t)
noncomputable def signalPastState (p q : ℕ) (θ : Vec (p+(q+1))) (M : Mat (p+(q+1)))
    (Y U : Signal) : ClosedState p q:=((θ,M),(fun i=>Y (-(i:ℤ)-1),fun i=>U (-(i:ℤ)-1)))

-- latex/main.tex:291-296,995-1016. A real restart retains the actual recorded filter state.
theorem polynomial_filter_translate (P : ℝ[X]) (f : Signal) (a t : ℤ) :
    polynomialFilter P (translateSignal a f) t=polynomialFilter P f (a+t) := by
  rw [polynomial_filter_coefficients,polynomial_filter_coefficients]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only [translateSignal]
  congr 2
  ring

theorem plant_kernel_boundary_state_translate (p q b : ℕ) (truth : Vec (p+(q+1)))
    (V : Matrix (Fin (p+(q+1))) (Fin b) ℝ) (Y U : Signal) (w w' : ℕ → ℝ) (N : ℕ) :
    plantKernelBoundaryState p q b truth V (translateSignal (N:ℤ) Y) (translateSignal (N:ℤ) U) w' 0=
      plantKernelBoundaryState p q b truth V Y U w N := by
  have ht (j : ℕ) : (N:ℤ)+(0-(j:ℤ)-1)=(N:ℤ)-(j:ℤ)-1 := by ring
  funext j
  rcases j with ⟨i,j⟩
  cases j with
  | inl j =>
    dsimp only [plantKernelBoundaryState,boundaryState,physicalPlantResidual,Pi.add_apply,Pi.sub_apply]
    simp only [Nat.cast_zero,polynomial_filter_translate,ht]
    ring
  | inr j =>
    dsimp only [plantKernelBoundaryState,boundaryState,physicalKernelResponse,Pi.add_apply]
    simp only [Nat.cast_zero,polynomial_filter_translate,ht]

theorem varying_signal_actual_past (p q : ℕ) (truth : Vec (p+(q+1)))
    (θ : ℕ → Vec (p+(q+1))) (θ₀ : Vec (p+(q+1))) (M : Mat (p+(q+1)))
    (Y U : Signal) (r w : ℕ → ℝ) :
    (∀ t : ℤ,t<0 → varyingOutputSignal p q truth θ (signalPastState p q θ₀ M Y U) r w t=Y t) ∧
    (∀ t : ℤ,t<0 → varyingInputSignal p q truth θ (signalPastState p q θ₀ M Y U) r w t=U t) := by
  constructor <;> intro t ht <;> cases t with
  | ofNat n => change (n:ℤ)<0 at ht;omega
  | negSucc n =>
    dsimp only [varyingOutputSignal,varyingInputSignal,signalPastState]
    congr 1
    omega

theorem varying_restart_kernel_state (p q b : ℕ) (truth : Vec (p+(q+1)))
    (V : Matrix (Fin (p+(q+1))) (Fin b) ℝ) (Y U : Signal) (w w' r : ℕ → ℝ)
    (θ : ℕ → Vec (p+(q+1))) (θ₀ : Vec (p+(q+1))) (M : Mat (p+(q+1))) (N : ℕ) :
    let sₙ:=signalPastState p q θ₀ M (translateSignal (N:ℤ) Y) (translateSignal (N:ℤ) U)
    plantKernelBoundaryState p q b truth V (varyingOutputSignal p q truth θ sₙ r w')
      (varyingInputSignal p q truth θ sₙ r w') w' 0=
        plantKernelBoundaryState p q b truth V Y U w N := by
  dsimp only
  have hp:=varying_signal_actual_past p q truth θ θ₀ M (translateSignal (N:ℤ) Y) (translateSignal (N:ℤ) U) r w'
  exact (plant_kernel_initial_state_congr p q b truth V _ _ _ _ w' w' hp.1 hp.2).trans
    (plant_kernel_boundary_state_translate p q b truth V Y U w w' N)

noncomputable def actualRestartPastState (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) : ClosedState p q:=
  signalPastState p q (Paper002.closedRun p q truth s₀ r w N).1.1
    (Paper002.closedRun p q truth s₀ r w N).1.2
    (translateSignal (N:ℤ) (observedOutputSignal p q truth s₀ r w))
    (translateSignal (N:ℤ) (observedInputSignal p q truth s₀ r w))

theorem actual_restart_physical_history (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    GuoBursts.physicalHistorySquare p q (actualRestartPastState p q truth s₀ r w N)=
      GuoBursts.physicalHistorySquare p q (Paper002.closedRun p q truth s₀ r w N) := by
  have hY (i : Fin p) : (actualRestartPastState p q truth s₀ r w N).2.1 i=
      (Paper002.closedRun p q truth s₀ r w N).2.1 i := by
    change observedOutputSignal p q truth s₀ r w ((N:ℤ)+(-(i.val:ℤ)-1))=_
    rw [show (N:ℤ)+(-(i.val:ℤ)-1)=(N:ℤ)-(i.val:ℤ)-1 by ring]
    rw [observedOutputSignal,if_pos (by have hi:=i.isLt;omega),actual_output_signal_history]
  have hU (i : Fin q) : (actualRestartPastState p q truth s₀ r w N).2.2 i=
      (Paper002.closedRun p q truth s₀ r w N).2.2 i := by
    change observedInputSignal p q truth s₀ r w ((N:ℤ)+(-(i.val:ℤ)-1))=_
    rw [show (N:ℤ)+(-(i.val:ℤ)-1)=(N:ℤ)-(i.val:ℤ)-1 by ring]
    rw [observedInputSignal,if_pos (by have hi:=i.isLt;omega),actual_input_signal_history]
  simp only [GuoBursts.physicalHistorySquare,hY,hU]

theorem actual_restart_kernel_state (p q b : ℕ) (truth : Vec (p+(q+1)))
    (V : Matrix (Fin (p+(q+1))) (Fin b) ℝ) (s₀ : ClosedState p q) (r w r' w' : ℕ → ℝ)
    (θ : ℕ → Vec (p+(q+1))) (N : ℕ) :
    plantKernelBoundaryState p q b truth V
      (varyingOutputSignal p q truth θ (actualRestartPastState p q truth s₀ r w N) r' w')
      (varyingInputSignal p q truth θ (actualRestartPastState p q truth s₀ r w N) r' w') w' 0=
        actualFullKernelState p q b truth V s₀ r w N := by
  rw [actual_full_kernel_state_as_plant]
  exact varying_restart_kernel_state p q b truth V (observedOutputSignal p q truth s₀ r w)
    (observedInputSignal p q truth s₀ r w) w w' r' θ _ _ N

end GramCov.FrozenTracking
