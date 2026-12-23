import Paper.BurstTerminalData
import Paper.SourceCoordinateRLS
import Paper.SourceRestartModel
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace GramCov.GlobalActual
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking GramCov.FrozenDerivative GramCov.LocalEnergy
open GramCov.RecordMeasure Paper002.Moment.BurstWindow
open scoped BigOperators

-- main.tex:1034-1055. The actual terminal raw LS energy is exactly its canonical energy, with the complete actual state and cross block unchanged.
theorem source_terminal_data_canonical_conditions {Ω : Type*}
    (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (Tfilter : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ) (A : GramCov.RLS.Mat m) (cn : Paper002.Vec m)
    (Vk : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (s_init : Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ) (ξ : ℕ→Ω→Paper002.Vec m)
    (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ) (L : Ω→ℝ) (Lstar ζ : ℝ) (n j : ℕ) (ω : Ω)
    (hdata : sourceTerminalData p q m k truth (sourceCoordinateMatrix p q m k Ac Bc S W) Ac Bc Tfilter cP A cn Vk s_init r w ξ Zprior L Lstar ζ n j ω) :
    let N:=n+(p+(q+1))+j
    let run:=Paper002.closedRun p q truth s_init (fun t=>r t ω) (fun t=>w t ω) N
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let M:=Γᵀ*run.1.2*Γ
    let e:=coordinateVector (canonicalError p q m k truth run.1.1 Ac Bc S W hbij)
    Lstar≤L ω ∧ L ω≤1+‖GramCov.euclideanOperator M‖ ∧
      (∀x : Paper002.Vec (m+(k+1)),L ω*coordinateSquare x≤x ⬝ᵥ(M*ᵥx)) ∧
      (e ⬝ᵥ(M*ᵥe)+
        ‖WithLp.toLp 2 (actualFullExpandedState p q m k (m+(k+1)) truth Ac Bc Tfilter cP A cn Vk s_init
          (fun t=>r t ω) (fun t=>w t ω) N)‖^2+
        1+Real.log (1+(1+‖GramCov.euclideanOperator M‖)/L ω))/L ω≤ζ ∧
      ‖GramCov.euclideanOperator (Zprior+crossPrefix (fun t=>GramCov.linearNoiseRun A cn (fun t (_ : Unit)=>w t ω) t ()+ξ t ω)
        (fun t=>fun i : Fin (k+1)=>(polynomialFilter Bc (actualInputSignal p q truth s_init (fun t=>r t ω) (fun t=>w t ω))-
          polynomialFilter Ac (actualOutputSignal p q truth s_init (fun t=>r t ω) (fun t=>w t ω))) ((t:ℤ)-(i:ℤ))) N)‖≤L ω := by
  dsimp only [sourceTerminalData] at hdata ⊢
  rcases hdata with ⟨hL,hH,hM,hsmall,hZ⟩
  refine ⟨hL,hH,?_,?_,hZ⟩
  · intro x
    simpa only [coordinate_square_euclidean] using hM x
  · have hv:=source_coordinate_energy_identity p q m k truth
      (Paper002.closedRun p q truth s_init (fun t=>r t ω) (fun t=>w t ω) (n+(p+(q+1))+j)).1.1 Ac Bc S W hbij
      (Paper002.closedRun p q truth s_init (fun t=>r t ω) (fun t=>w t ω) (n+(p+(q+1))+j)).1.2
    dsimp only at hv
    rw [hv]
    exact hsmall

-- main.tex:350-365,1034-1055. A local restarted nonexit event is the exact original closed-run tail event.
theorem source_canonical_capture_restart {Ω : Type*} (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s_init : Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ) (N : ℕ) (δ : ℝ) :
    {ω | ∀l : ℕ,‖WithLp.toLp 2 (coordinateVector (canonicalError p q m k truth
      (Paper002.closedRun p q truth (Paper002.closedRun p q truth s_init (fun t=>r t ω) (fun t=>w t ω) N)
        (fun t=>r (N+t) ω) (fun t=>w (N+t) ω) l).1.1 Ac Bc S W hbij))‖<δ}=
    {ω | ∀l : ℕ,‖WithLp.toLp 2 (coordinateVector (canonicalError p q m k truth
      (Paper002.closedRun p q truth s_init (fun t=>r t ω) (fun t=>w t ω) (N+l)).1.1 Ac Bc S W hbij))‖<δ} := by
  simp only [GramCov.Restart.source_closed_run_restart]
end GramCov.GlobalActual
