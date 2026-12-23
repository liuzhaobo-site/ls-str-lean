import Paper.BurstWeakInputEndpoint
import Paper.BurstRetainedRecordEndpoint
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FrozenTracking
open GramCov.LocalEnergy GramCov.GrowthState GramCov.SourceWeak GramCov.RecordMeasure Paper002.Moment.BurstWindow

-- latex/main.tex:325-329,1034-1055. The actual original T row state, forced by the actual q=Bc U-Ac Y, has geometric decay of the same retained initial state.
theorem source_actual_record_row_endpoint (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Ac Bc P : ℝ[X]) (hAc : Ac.coeff 0=0) (hA : Ac.natDegree≤p) (hBc : Bc.natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z Bc≠0)
    (c : ℕ → ℝ) (hc : (Bc:PowerSeries ℝ)*PowerSeries.mk c=(P:PowerSeries ℝ))
    (a K : ℝ) (ha : 0<a) (ha1 : a<1) (hK : 0≤K) (hcgeom : ∀j : ℕ,|c j|≤K*a^j) :
    ∃ δ C ρ : ℝ,0<δ ∧ 0<C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(s₀ : ClosedState p q) (r w : ℕ → ℝ) (T : ℕ) (H L : ℝ) (start : ℤ),
      0≤H → 0≤L → start≤0 → GuoBursts.physicalHistorySquare p q s₀≤H^2 →
      (∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w j)≠0) →
      (∀j<T,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w j).1.1-truth)‖≤δ) →
      (∀j<T,(r j)^2+(w j)^2≤L^2) →
      let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
        polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
      ∀N≤T,max P.natDegree Bc.natDegree≤N →
      ‖WithLp.toLp 2 (boundaryState P Bc (retainedRecord start (N:ℤ) qsig)
        (realRecordResponse (retainedRecord start (N:ℤ) qsig) c) (N:ℤ))‖≤
      C*ρ^N*(‖WithLp.toLp 2 (boundaryState P Bc (retainedRecord start 0 qsig)
        (realRecordResponse (retainedRecord start 0 qsig) c) 0)‖+H)+C*L := by
  dsimp only
  obtain ⟨δ,Cq,b,hδ,hCq,hb,hb1,hinput⟩:=source_transition_weak_input_envelope p q truth hB Ac Bc hAc hA hBc
  obtain ⟨Cr,ρ,hCr,hρ,hρ1,hrecord⟩:=stable_retained_record_state_envelope P Bc hmin c hc a K b ha ha1 hK hcgeom hb hb1
  let C:=Cr*(1+Cq)
  have hC : 0<C:=mul_pos hCr (by linarith)
  have hCrC : Cr≤C:=by dsimp [C];nlinarith [mul_pos hCr hCq]
  have hCrqC : Cr*Cq≤C:=by dsimp [C];linarith
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro s₀ r w T H L start hH hL hstart hphysical hgain hclose hforce N hNT hN
  let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
    polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
  have hh:=hrecord qsig start hstart (Cq*H) (Cq*L) T
    (mul_nonneg hCq.le hH) (mul_nonneg hCq.le hL)
    (fun n hn=>by
      have hi:=hinput s₀ r w T H L hH hL hphysical hgain hclose hforce n hn
      change |qsig (n:ℤ)|≤_
      nlinarith only [hi]) N hNT hN
  have hI : 0≤‖WithLp.toLp 2 (boundaryState P Bc (retainedRecord start 0 qsig)
      (realRecordResponse (retainedRecord start 0 qsig) c) 0)‖:=norm_nonneg _
  have hscaleI:=mul_le_mul_of_nonneg_right hCrC
    (mul_nonneg (pow_nonneg hρ.le N) hI)
  have hscaleH:=mul_le_mul_of_nonneg_right hCrqC
    (mul_nonneg (pow_nonneg hρ.le N) hH)
  have hscaleL:=mul_le_mul_of_nonneg_right hCrqC hL
  nlinarith only [hh,hscaleI,hscaleH,hscaleL]

end GramCov.FrozenTracking
