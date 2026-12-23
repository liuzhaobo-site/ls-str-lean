import Paper.BurstGlobalWeakEndpoint
import Paper.BurstRecordInputEndpoint
import Paper.BurstRecordTranslation
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FrozenTracking
open GramCov.LocalEnergy GramCov.GrowthState GramCov.SourceWeak GramCov.RecordMeasure Paper002.Moment.BurstWindow

-- latex/main.tex:325-329,1034-1055. The record at global N is retained exactly; its original start is shifted by N, not reset.
theorem source_global_record_endpoint (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (hA : Ac.natDegree≤p) (hBc : Bc.natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z Bc≠0)
    (P : Fin m → ℝ[X]) (c : Fin m → ℕ → ℝ)
    (hc : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (c i)=(P i:PowerSeries ℝ)) :
    ∃δ C ρ : ℝ,0<δ ∧ 0<C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(s₀ : ClosedState p q) (r w : ℕ → ℝ) (N T : ℕ) (H L : ℝ) (start : ℤ),
      0≤H → 0≤L → start≤0 → GuoBursts.physicalHistorySquare p q (Paper002.closedRun p q truth s₀ r w N)≤H^2 →
      (∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w (N+j))≠0) →
      (∀j<T,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w (N+j)).1.1-truth)‖≤δ) →
      (∀j<T,(r (N+j))^2+(w (N+j))^2≤L^2) → k≤T → (∀i,max (P i).natDegree Bc.natDegree≤T) →
      let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
        polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
      ‖WithLp.toLp 2 (actualRecordState P Bc k start ((N+T:ℕ):ℤ) qsig c)‖≤
        C*ρ^T*(‖WithLp.toLp 2 (actualRecordState P Bc k start (N:ℤ) qsig c)‖+H)+C*L := by
  dsimp only
  obtain ⟨δ,Cq,b,hδ,hCq,hb,hb1,hinput⟩:=source_global_weak_input_envelope p q truth hB Ac Bc hAc hA hBc
  obtain ⟨Cr,ρ,hCr,hρ,hρ1,hrecord⟩:=actual_record_state_input_envelope P Bc k hmin c hc b hb hb1
  let C:=Cr*(1+Cq)
  have hC : 0<C:=mul_pos hCr (by linarith)
  have hCrC : Cr≤C:=by dsimp [C];nlinarith [mul_pos hCr hCq]
  have hCrqC : Cr*Cq≤C:=by dsimp [C];linarith
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro s₀ r w N T H L start hH hL hstart hphysical hgain hclose hforce hk hN
  let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
    polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
  have hstart' : start-(N:ℤ)≤0:=by omega
  have hh:=hrecord (fun t=>qsig ((N:ℤ)+t)) (start-(N:ℤ)) (Cq*H) (Cq*L) T
    hstart' (mul_nonneg hCq.le hH) (mul_nonneg hCq.le hL)
    (fun n hn=>by
      have hi:=hinput s₀ r w N T H L hH hL hphysical hgain hclose hforce n hn
      change |qsig ((N+n:ℕ):ℤ)|≤_ at hi
      rw [Nat.cast_add] at hi
      nlinarith only [hi]) T le_rfl hk hN
  rw [actual_record_state_time_shift,actual_record_state_time_shift] at hh
  simp only [add_zero,←Nat.cast_add] at hh
  let I:=‖WithLp.toLp 2 (actualRecordState P Bc k start (N:ℤ) qsig c)‖
  have hI : 0≤I:=norm_nonneg _
  have hscaleI:=mul_le_mul_of_nonneg_right hCrC (mul_nonneg (pow_nonneg hρ.le T) hI)
  have hscaleH:=mul_le_mul_of_nonneg_right hCrqC (mul_nonneg (pow_nonneg hρ.le T) hH)
  have hscaleL:=mul_le_mul_of_nonneg_right hCrqC hL
  change ‖WithLp.toLp 2 (actualRecordState P Bc k start ((N+T:ℕ):ℤ) qsig c)‖≤Cr*ρ^T*(I+Cq*H)+Cr*(Cq*L) at hh
  change ‖WithLp.toLp 2 (actualRecordState P Bc k start ((N+T:ℕ):ℤ) qsig c)‖≤C*ρ^T*(I+H)+C*L
  nlinarith only [hh,hscaleI,hscaleH,hscaleL]

end GramCov.FrozenTracking
