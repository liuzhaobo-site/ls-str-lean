import Paper.BurstBoundaryFamilyEndpoint
import Paper.BurstKernelFullProjection
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Polynomial Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure

theorem boundary_state_time_shift (P B : ℝ[X]) (h y : ℤ → ℝ) (N t : ℤ) :
    boundaryState P B (fun s=>h (N+s)) (fun s=>y (N+s)) t=boundaryState P B h y (N+t) := by
  ext j
  cases j <;> simp only [boundaryState] <;> congr 1 <;> ring

end GramCov.RecordMeasure
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure

-- latex/main.tex:291-296,325-329,1034-1055. The true global χ_N is retained, uniformly over all actual controllers.
theorem actual_kernel_state_endpoint (p q m : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin m) ℝ)
    (hker : ∀i : Fin m,∀j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(fun a=>V a i)=0) :
    ∃C ρ : ℝ,0<C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(s₀ : ClosedState p q) (r w : ℕ → ℝ) (N T : ℕ) (L : ℝ),0≤L → q≤T →
      (∀j<T,|w (N+j)|≤L) →
      ‖WithLp.toLp 2 (actualFullKernelState p q m truth V s₀ r w (N+T))‖≤
        C*ρ^T*‖WithLp.toLp 2 (actualFullKernelState p q m truth V s₀ r w N)‖+C*L := by
  let P:=fun i : Fin m=> -(impulseInputPolynomial p q (fun a=>V a i))
  let B:=impulseInputPolynomial p q truth
  obtain ⟨C,ρ,hC,hρ,hρ1,hfamily⟩:=stable_boundary_family_endpoint P B hmin (1/2) (by norm_num) (by norm_num)
  refine ⟨C,ρ,hC,hρ,hρ1,?_⟩
  intro s₀ r w N T L hL hq hw
  let h:=actualNoiseSignal w+observedPlantResidual p q truth s₀ r w
  let y:=fun i : Fin m=>observedKernelResponse p q truth (fun a=>V a i) s₀ r w
  have heq (i : Fin m) (n : ℕ) : polynomialFilter B (fun s=>y i ((N:ℤ)+s)) (n:ℤ)=
      polynomialFilter (P i) (fun s=>h ((N:ℤ)+s)) (n:ℤ):=by
    rw [polynomial_filter_time_shift,polynomial_filter_time_shift]
    exact congrFun (observed_kernel_filter_identity p q truth (fun a=>V a i) (hker i) s₀ r w) _
  have hinput (n : ℕ) (hn : n<T) : |h ((N:ℤ)+(n:ℤ))|≤0*(1/2)^n+L:=by
    rw [←Nat.cast_add]
    simpa only [h,Pi.add_apply,observed_residual_zero_nonnegative,actualNoiseSignal,
      add_zero,zero_mul,zero_add] using hw n hn
  have hdeg (v : Vec (p+(q+1))) : (impulseInputPolynomial p q v).natDegree≤q:=by
    rw [input_polynomial_ofFn]
    have hh:=Polynomial.ofFn_natDegree_lt (show 1≤q+1 by omega) (fun i : Fin (q+1)=>v (Fin.natAdd p i))
    omega
  have hPi (i : Fin m) : (P i).natDegree≤q:=by
    simpa only [P,Polynomial.natDegree_neg] using hdeg (fun a=>V a i)
  have hh:=hfamily (fun s=>h ((N:ℤ)+s)) (fun i s=>y i ((N:ℤ)+s)) 0 L T (le_refl 0) hL heq hinput T le_rfl
    (fun i=>max_le ((hPi i).trans hq) ((hdeg truth).trans hq))
  simp only [boundary_state_time_shift,add_zero] at hh
  have hs (t : ℕ) : (fun j : KernelBoundaryIndex p q m truth V=>
      boundaryState (P j.1) B h (y j.1) ((N:ℤ)+(t:ℤ)) j.2)=
      actualFullKernelState p q m truth V s₀ r w (N+t):=by
    ext j
    simp only [actualFullKernelState,P,B,h,y,Nat.cast_add]
  have hs0 : (fun j : KernelBoundaryIndex p q m truth V=>boundaryState (P j.1) B h (y j.1) (N:ℤ) j.2)=
      actualFullKernelState p q m truth V s₀ r w N:=by simpa only [Nat.cast_zero,add_zero,Nat.add_zero] using hs 0
  rw [hs T,hs0] at hh
  simpa only [Nat.add_zero,add_zero] using hh

end Paper002.Moment.BurstWindow
