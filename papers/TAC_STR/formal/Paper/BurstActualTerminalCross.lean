import Paper.BurstTerminalCross
import Paper.BurstActualCrossHomogeneous
import Paper.BurstWeakApplication
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow

theorem cross_prefix_restart {m k : ℕ} (g : ℕ → Vec m) (ψ : ℕ → Vec k) (N T : ℕ) :
    crossPrefix g ψ (N+T)=crossPrefix g ψ N+crossPrefix (fun t=>g (N+t)) (fun t=>ψ (N+t)) T := by
  unfold crossPrefix
  exact Finset.sum_range_add _ N T

-- latex/main.tex:325-329,1041-1055. Exact original Z_N plus all actual future cross rows; no restart discards the prior record.
theorem source_actual_cross_restart_three_parts (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc : ℝ[X]) (cD : ℕ → ℝ) (hinv : (D:PowerSeries ℝ)*PowerSeries.mk cD=1)
    (A : GramCov.RLS.Mat m) (c : Vec m) (ξ : ℕ → Vec m)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ) (N T : ℕ) :
    let qglobal:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
    let qsig:=fun u : ℤ=>qglobal ((N:ℤ)+u)
    let qd:=initialKnownWeakSignal D cD qsig (natInnovationSignal (fun j=>r (N+j)))
    let qe:=residualWeakSignal cD (actualWeakResidual D qsig (fun j=>r (N+j)))
    let ψd:=fun t : ℕ=>fun i : Fin (k+1)=>qd ((t:ℤ)-(i:ℤ))
    let ψe:=fun t : ℕ=>fun i : Fin (k+1)=>qe ((t:ℤ)-(i:ℤ))
    let z:=fun t=>GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w j) t ()
    let g0:=fun t=>GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w (N+j)) t ()
    let gh:=fun t=>(A^t)*ᵥz N+ξ (N+t)
    let Z:=fun n=>Zprior+crossPrefix (fun t=>z t+ξ t) (fun t=>fun i : Fin (k+1)=>qglobal ((t:ℤ)-(i:ℤ))) n
    Z (N+T)=Z N+crossPrefix g0 ψd T+crossPrefix gh ψd T+crossPrefix (fun t=>gh t+g0 t) ψe T := by
  dsimp only
  let qglobal:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
    polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
  let qsig:=fun u : ℤ=>qglobal ((N:ℤ)+u)
  let qd:=initialKnownWeakSignal D cD qsig (natInnovationSignal (fun j=>r (N+j)))
  let qe:=residualWeakSignal cD (actualWeakResidual D qsig (fun j=>r (N+j)))
  have hq:=actual_weak_known_decomposition D cD qsig (natInnovationSignal (fun j=>r (N+j)))
    (actualWeakResidual D qsig (fun j=>r (N+j))) hinv (actual_weak_residual_equation D qsig (fun j=>r (N+j)))
  rw [cross_prefix_restart]
  have hg (t : ℕ) : GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w j) (N+t) ()+ξ (N+t)=
      ((A^t)*ᵥGramCov.linearNoiseRun A c (fun j (_ : Unit)=>w j) N ()+ξ (N+t))+
        GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w (N+j)) t ():=by
    rw [GramCov.AuxiliaryCovariance.linear_noise_after_history]
    abel
  have hψ (t : ℕ) : (fun i : Fin (k+1)=>qglobal (((N+t:ℕ):ℤ)-(i:ℤ)))=
      (fun i : Fin (k+1)=>qd ((t:ℤ)-(i:ℤ)))+(fun i : Fin (k+1)=>qe ((t:ℤ)-(i:ℤ))):=by
    funext i
    have hh:=congrFun hq ((t:ℤ)-(i:ℤ))
    change qsig ((t:ℤ)-(i:ℤ))=qd ((t:ℤ)-(i:ℤ))+qe ((t:ℤ)-(i:ℤ)) at hh
    change qglobal (((N+t:ℕ):ℤ)-(i:ℤ))=_
    convert hh using 1
    dsimp only [qsig]
    congr 1
    push_cast
    ring
  have he : crossPrefix (fun t=>GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w j) (N+t) ()+ξ (N+t))
      (fun t=>fun i : Fin (k+1)=>qglobal (((N+t:ℕ):ℤ)-(i:ℤ))) T=
      crossPrefix (fun t=>((A^t)*ᵥGramCov.linearNoiseRun A c (fun j (_ : Unit)=>w j) N ()+ξ (N+t))+
        GramCov.linearNoiseRun A c (fun j (_ : Unit)=>w (N+j)) t ())
      (fun t=>(fun i : Fin (k+1)=>qd ((t:ℤ)-(i:ℤ)))+(fun i : Fin (k+1)=>qe ((t:ℤ)-(i:ℤ)))) T:=by
    congr 1
    · funext t;exact hg t
    · funext t;exact hψ t
  rw [he,cross_prefix_three_part_decomposition]
  abel

end GramCov.RecordMeasure
