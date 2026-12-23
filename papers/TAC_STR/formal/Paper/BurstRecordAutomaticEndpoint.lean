import Paper.BurstRecordVectorEndpoint
import Paper.BurstRationalEnvelope
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FrozenTracking
open GramCov.LocalEnergy GramCov.GrowthState GramCov.SourceWeak GramCov.RecordMeasure Paper002.Moment.BurstWindow

-- latex/main.tex:325-329,1034-1055. The actual cP is kept unchanged and its geometric bound is derived from original minimum phase.
theorem source_actual_record_vector_automatic (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (hA : Ac.natDegree≤p) (hBc : Bc.natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z Bc≠0)
    (P : Fin m → ℝ[X]) (c : Fin m → ℕ → ℝ)
    (hc : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (c i)=(P i:PowerSeries ℝ))
    :
    ∃ δ C ρ : ℝ,0<δ ∧ 0<C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(s₀ : ClosedState p q) (r w : ℕ → ℝ) (T : ℕ) (H L : ℝ) (start : ℤ),
      0≤H → 0≤L → start≤0 → GuoBursts.physicalHistorySquare p q s₀≤H^2 →
      (∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j)≠0) →
      (∀j<T,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w j).1.1-truth)‖≤δ) →
      (∀j<T,(r j)^2+(w j)^2≤L^2) →
      let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
        polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
      ∀N≤T,k≤N → (∀i,max (P i).natDegree Bc.natDegree≤N) →
      ‖WithLp.toLp 2 (actualRecordState P Bc k start (N:ℤ) qsig c)‖≤
        C*ρ^N*(‖WithLp.toLp 2 (actualRecordState P Bc k start 0 qsig c)‖+H)+C*L := by
  obtain ⟨a,K,ha,ha1,hK,hgeom⟩:=actual_rational_family_geometric P Bc hmin c hc
  exact source_actual_record_vector_endpoint p q m k truth hB Ac Bc hAc hA hBc hmin P c hc a K ha ha1 hK.le hgeom

end GramCov.FrozenTracking
