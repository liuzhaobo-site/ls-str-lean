import Paper.BurstTerminalData
import Paper.BurstFirSpectrum
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.GlobalActual
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy Paper002.Moment.BurstWindow

-- main.tex333-336,1034-1038. Entry proved with a positive lower bound remains valid for the actual larger smallest eigenvalue.
theorem source_entry_budget_antitone (V H L ell : ℝ) (hV : 0≤V) (hH : 0≤H) (hL : 0<L) (hLe : L≤ell) :
    (V+1+Real.log (1+H/ell))/ell≤(V+1+Real.log (1+H/L))/L := by
  have hell : 0<ell:=hL.trans_le hLe
  have hdiv : H/ell≤H/L:=div_le_div_of_nonneg_left hH hL hLe
  have harg : 0<1+H/ell:=by positivity
  have hlog : Real.log (1+H/ell)≤Real.log (1+H/L):=
    Real.log_le_log harg (add_le_add_left hdiv 1)
  have hnum : 0≤V+1+Real.log (1+H/L):=by
    have hh : 0≤Real.log (1+H/L):=Real.log_nonneg (by linarith only [div_nonneg hH hL.le])
    linarith only [hV,hh]
  exact (div_le_div_of_nonneg_right (add_le_add_left hlog (V+1)) hell.le).trans
    (div_le_div_of_nonneg_left hnum hL hLe)

-- The terminal slice implies the original literal Entry with L=lambda_min(M), not merely a surrogate scalar lower bound.
theorem source_terminal_data_smallest_eigenvalue {Ω : Type*} (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (Γ : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (Ac Bc : ℝ[X]) (Tfilter : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ)
    (A : GramCov.RLS.Mat m) (cnoise : Paper002.Vec m)
    (V : Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ)
    (s_init : Paper002.ClosedState p q) (hI : s_init.1.2.PosDef) (r w : ℕ→Ω→ℝ)
    (ξ : ℕ→Ω→Paper002.Vec m) (Zprior : Matrix (Fin m) (Fin (k+1)) ℝ)
    (L : Ω→ℝ) (Lstar ζ : ℝ) (hLstar : 0<Lstar) (n j : ℕ) (ω : Ω)
    (hdata : sourceTerminalData p q m k truth Γ Ac Bc Tfilter cP A cnoise V s_init r w ξ Zprior L Lstar ζ n j ω) :
    let N:=n+(p+(q+1))+j
    let run:=Paper002.closedRun p q truth s_init (fun t=>r t ω) (fun t=>w t ω) N
    let M:=Γᵀ*run.1.2*Γ
    let hM:=actual_rectangular_information_hermitian p q (m+(k+1)) truth Γ s_init hI
      (fun t=>r t ω) (fun t=>w t ω) N
    let ell:=smallestEigenvalue (show 0<m+(k+1) by omega) M hM
    let qglobal:=polynomialFilter Bc (actualInputSignal p q truth s_init (fun t=>r t ω) (fun t=>w t ω))-
      polynomialFilter Ac (actualOutputSignal p q truth s_init (fun t=>r t ω) (fun t=>w t ω))
    let z:=fun t=>GramCov.linearNoiseRun A cnoise (fun t (_ : Unit)=>w t ω) t ()
    Lstar≤ell ∧
      ‖GramCov.euclideanOperator (Zprior+crossPrefix (fun t=>z t+ξ t ω)
        (fun t=>fun i : Fin (k+1)=>qglobal ((t:ℤ)-(i:ℤ))) N)‖≤ell ∧
      (Paper002.energy run.1.2 (run.1.1-truth)+
        ‖WithLp.toLp 2 (actualFullExpandedState p q m k (m+(k+1)) truth Ac Bc Tfilter cP A cnoise V
          s_init (fun t=>r t ω) (fun t=>w t ω) N)‖^2+
        1+Real.log (1+(1+‖GramCov.euclideanOperator M‖)/ell))/ell≤ζ := by
  dsimp only [sourceTerminalData] at hdata ⊢
  let N:=n+(p+(q+1))+j
  let run:=Paper002.closedRun p q truth s_init (fun t=>r t ω) (fun t=>w t ω) N
  let M:=Γᵀ*run.1.2*Γ
  have hM:=actual_rectangular_information_hermitian p q (m+(k+1)) truth Γ s_init hI
    (fun t=>r t ω) (fun t=>w t ω) N
  have hLe:=smallest_eigenvalue_quadratic_lower (show 0<m+(k+1) by omega) M hM (L ω) hdata.2.2.1
  have hV : 0≤Paper002.energy run.1.2 (run.1.1-truth):=
    (Paper002.closed_information_positive p q truth s_init hI (fun t=>r t ω) (fun t=>w t ω) N).posSemidef.2 _
  have hmono:=source_entry_budget_antitone
    (Paper002.energy run.1.2 (run.1.1-truth)+
      ‖WithLp.toLp 2 (actualFullExpandedState p q m k (m+(k+1)) truth Ac Bc Tfilter cP A cnoise V
        s_init (fun t=>r t ω) (fun t=>w t ω) N)‖^2)
    (1+‖GramCov.euclideanOperator M‖) (L ω) _ (add_nonneg hV (sq_nonneg _))
    (by positivity) (hLstar.trans_le hdata.1) hLe
  exact ⟨hdata.1.trans hLe,hdata.2.2.2.2.trans hLe,hmono.trans hdata.2.2.2.1⟩
end GramCov.GlobalActual
