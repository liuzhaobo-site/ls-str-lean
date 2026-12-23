import Paper.BurstKernelFullSignals
import Paper.BurstExpandedState
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.RecordMeasure GramCov.SourceWeak

noncomputable def actualFullKernelState (p q a : ℕ) (truth : Vec (p+(q+1)))
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s₀ : ClosedState p q) (r w : ℕ → ℝ)
    (N : ℕ) : KernelBoundaryIndex p q a truth V → ℝ :=
  fun j=>boundaryState (-(impulseInputPolynomial p q (fun b=>V b j.1))) (impulseInputPolynomial p q truth)
    (actualNoiseSignal w+observedPlantResidual p q truth s₀ r w)
    (observedKernelResponse p q truth (fun b=>V b j.1) s₀ r w) (N:ℤ) j.2

-- All original times are included: the fixed realization keeps the finite plant history residual in its input history.
theorem actual_full_kernel_state_step (p q : ℕ) (truth v : Vec (p+(q+1)))
    (hB : (impulseInputPolynomial p q truth).coeff 0≠0)
    (hker : ∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥv=0)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    let P:= -(impulseInputPolynomial p q v)
    let B:=impulseInputPolynomial p q truth
    let f:=observedKernelResponse p q truth v s₀ r w
    let h:=actualNoiseSignal w+observedPlantResidual p q truth s₀ r w
    boundaryState P B h f ((N:ℤ)+1)=boundaryStepLinear P B (boundaryState P B h f (N:ℤ))+
      w N • strictBoundaryInput P B := by
  dsimp only
  have hP : (-(impulseInputPolynomial p q v)).coeff 0=0 := by
    rw [Polynomial.coeff_neg,kernel_input_zero_constant p q truth v hker,neg_zero]
  have hh:=strict_boundary_state_step (-(impulseInputPolynomial p q v)) (impulseInputPolynomial p q truth)
    (actualNoiseSignal w+observedPlantResidual p q truth s₀ r w) (observedKernelResponse p q truth v s₀ r w) (N:ℤ)
    hB hP (congrFun (observed_kernel_filter_identity p q truth v hker s₀ r w) (N:ℤ))
  simpa only [Pi.add_apply,actualNoiseSignal,observed_residual_zero_nonnegative,add_zero] using hh

theorem actual_full_kernel_state_late (p q a : ℕ) (truth : Vec (p+(q+1)))
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s₀ : ClosedState p q) (r w : ℕ → ℝ)
    (N : ℕ) (hN : q≤N) :
    actualFullKernelState p q a truth V s₀ r w N=actualKernelBoundaryState p q a truth V s₀ r w N := by
  have hdeg (v : Vec (p+(q+1))) : (impulseInputPolynomial p q v).natDegree≤q := by
    rw [input_polynomial_ofFn]
    have hh:=Polynomial.ofFn_natDegree_lt (show 1≤q+1 by omega) (fun j : Fin (q+1)=>v (Fin.natAdd p j))
    omega
  ext j
  rcases j with ⟨i,j⟩
  cases j with
  | inl j=>
    have hd : j.val<q:=lt_of_lt_of_le (by simpa only [Polynomial.natDegree_neg] using j.isLt) (hdeg (fun b=>V b i))
    have he : (N:ℤ)-(j.val:ℤ)-1=((N-j.val-1:ℕ):ℤ):=by omega
    change (actualNoiseSignal w+observedPlantResidual p q truth s₀ r w) ((N:ℤ)-(j.val:ℤ)-1)=
      actualNoiseSignal w ((N:ℤ)-(j.val:ℤ)-1)
    rw [he]
    simp only [Pi.add_apply,observed_residual_zero_nonnegative,add_zero]
  | inr j=>
    have hd : j.val<q:=lt_of_lt_of_le j.isLt (hdeg truth)
    have he : (N:ℤ)-(j.val:ℤ)-1=((N-j.val-1:ℕ):ℤ):=by omega
    change observedKernelResponse p q truth (fun b=>V b i) s₀ r w ((N:ℤ)-(j.val:ℤ)-1)=
      causalSignal (fun n=>closedTrajectory p q truth s₀ r w n ⬝ᵥ(fun b=>V b i)) ((N:ℤ)-(j.val:ℤ)-1)
    rw [he]
    unfold observedKernelResponse
    rw [←observed_projection_filter_pairing]
    simp only [causalSignal,Int.natCast_nonneg,if_true,Int.toNat_natCast]

noncomputable def actualFullExpandedState (p q m k a : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (P : Fin m → ℝ[X]) (cP : Fin m → ℕ → ℝ)
    (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    ExpandedStateIndex p q m k a truth P Bc V → ℝ :=fun j=>match j with
    | Sum.inr (Sum.inr (Sum.inr i))=>actualFullKernelState p q a truth V s₀ r w N i
    | _=>actualExpandedState p q m k a truth Ac Bc P cP F c V s₀ r w N j

theorem actual_full_expanded_state_late (p q m k a : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (P : Fin m → ℝ[X]) (cP : Fin m → ℕ → ℝ)
    (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) (hN : q≤N) :
    actualFullExpandedState p q m k a truth Ac Bc P cP F c V s₀ r w N=
      actualExpandedState p q m k a truth Ac Bc P cP F c V s₀ r w N := by
  ext j
  cases j with
  | inl i=>rfl
  | inr j=>
    cases j with
    | inl i=>rfl
    | inr j=>
      cases j with
      | inl i=>rfl
      | inr i=>
        exact congrFun (actual_full_kernel_state_late p q a truth V s₀ r w N hN) i

theorem actual_full_expanded_state_burst (p q m k a : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (P : Fin m → ℝ[X]) (cP : Fin m → ℕ → ℝ)
    (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    actualFullExpandedState p q m k a truth Ac Bc P cP F c V s₀ r w (n+(p+(q+1)))=
      actualExpandedState p q m k a truth Ac Bc P cP F c V s₀ r w (n+(p+(q+1))) :=
  actual_full_expanded_state_late p q m k a truth Ac Bc P cP F c V s₀ r w _ (by omega)

end Paper002.Moment.BurstWindow
