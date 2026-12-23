import Paper.SourceFiniteExpandedHistory
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace GramCov.GlobalActual
open Real Matrix Polynomial Paper002 Paper002.Moment
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy Paper002.Moment.BurstWindow
open scoped BigOperators

-- main.tex350–366: every actual first-stage test is identical under the preserved finite original history.
-- In particular, the complete cross prefix and the retained filter record are transferred, not postulated equal.
theorem source_burst_data_finite_history {Ω : Type*} (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (P : Matrix (Fin (m+(k+1))) (Fin (m+(k+1))) ℝ)
    (Γphysical : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (Ac Bc : ℝ[X]) (Tfilter : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ)
    (A : GramCov.RLS.Mat m) (cnoise : GramCov.RLS.Vec m)
    (s_init : Paper002.ClosedState p q) (r₁ r₂ w₁ w₂ : ℕ→Ω→ℝ)
    (ξ : ℕ→Ω→Paper002.Vec m) (Cξ : Ω→ℝ) (ρ γ : ℝ)
    (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ) (clower Cupper ε : ℝ) (n : ℕ) (ω : Ω)
    (hr : ∀j≤n+(p+(q+1)),r₁ j ω=r₂ j ω) (hw : ∀j≤n+(p+(q+1)),w₁ j ω=w₂ j ω) :
    sourceBurstData p q m k truth P Γphysical Ac Bc Tfilter cP A cnoise s_init r₁ w₁ ξ Cξ ρ γ Zprior clower Cupper ε n ω↔
    sourceBurstData p q m k truth P Γphysical Ac Bc Tfilter cP A cnoise s_init r₂ w₂ ξ Cξ ρ γ Zprior clower Cupper ε n ω := by
  classical
  let N:=n+(p+(q+1))
  have hh:=source_actual_finite_signal_history p q truth s_init (fun j=>r₁ j ω) (fun j=>r₂ j ω)
    (fun j=>w₁ j ω) (fun j=>w₂ j ω) N hr hw
  have hrun:=hh.1 N le_rfl
  have hrunn:=hh.1 n (by omega)
  have hinput : Paper002.closedInput p q (Paper002.closedRun p q truth s_init (fun j=>r₁ j ω) (fun j=>w₁ j ω) n) (r₁ n ω)=
      Paper002.closedInput p q (Paper002.closedRun p q truth s_init (fun j=>r₂ j ω) (fun j=>w₂ j ω) n) (r₂ n ω):=by
    rw [hrunn,hr n (by omega)]
  have hq:=source_actual_finite_weak_history p q truth s_init (fun j=>r₁ j ω) (fun j=>r₂ j ω)
    (fun j=>w₁ j ω) (fun j=>w₂ j ω) N hr hw Ac Bc
  have hz:=source_linear_noise_finite_history m A cnoise (fun j=>w₁ j ω) (fun j=>w₂ j ω) N hw
  have ha:=source_full_state_finite_history p q m k (m+(k+1)) truth Ac Bc Tfilter cP A cnoise
    (Γphysical*(1-P)) s_init (fun j=>r₁ j ω) (fun j=>r₂ j ω) (fun j=>w₁ j ω) (fun j=>w₂ j ω) N
    (by omega) hr hw
  have hk:=source_kernel_state_finite_history p q (m+(k+1)) truth (Γphysical*(1-P)) s_init
    (fun j=>r₁ j ω) (fun j=>r₂ j ω) (fun j=>w₁ j ω) (fun j=>w₂ j ω) N (by omega) hr hw
  have hZ : Zprior+crossPrefix
      (fun t=>GramCov.linearNoiseRun A cnoise (fun j (_ : Unit)=>w₁ j ω) t ()+ξ t ω)
      (fun t=>fun i : Fin (k+1)=>(polynomialFilter Bc (actualInputSignal p q truth s_init (fun j=>r₁ j ω) (fun j=>w₁ j ω))-
        polynomialFilter Ac (actualOutputSignal p q truth s_init (fun j=>r₁ j ω) (fun j=>w₁ j ω))) ((t:ℤ)-(i:ℤ))) N=
    Zprior+crossPrefix
      (fun t=>GramCov.linearNoiseRun A cnoise (fun j (_ : Unit)=>w₂ j ω) t ()+ξ t ω)
      (fun t=>fun i : Fin (k+1)=>(polynomialFilter Bc (actualInputSignal p q truth s_init (fun j=>r₂ j ω) (fun j=>w₂ j ω))-
        polynomialFilter Ac (actualOutputSignal p q truth s_init (fun j=>r₂ j ω) (fun j=>w₂ j ω))) ((t:ℤ)-(i:ℤ))) N:=by
    unfold crossPrefix
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    congr 1
    · dsimp only
      rw [hz t (by have hh:=Finset.mem_range.mp ht;omega)]
    · funext i
      exact hq _ (by have hh:=Finset.mem_range.mp ht;omega)
  unfold sourceBurstData
  dsimp only
  rw [hinput,hrun,ha,hk,hz N le_rfl,hZ]
end GramCov.GlobalActual
