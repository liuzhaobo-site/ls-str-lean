import Paper.BurstBoundaryStateEnvelope
import Paper.RecordReference
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial PowerSeries Paper002
open scoped BigOperators
namespace GramCov.RecordMeasure

-- latex/main.tex:325-329,1034-1055. Exact original record at its fixed start is retained; no artificial restart at zero.
theorem stable_retained_record_state_envelope (P B : ℝ[X])
    (hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (c : ℕ → ℝ) (hc : (B:PowerSeries ℝ)*PowerSeries.mk c=(P:PowerSeries ℝ))
    (a K b : ℝ) (ha : 0<a) (ha1 : a<1) (hK : 0≤K)
    (hcgeom : ∀j : ℕ,|c j|≤K*a^j) (hb : 0<b) (hb1 : b<1) :
    ∃ C ρ : ℝ,0<C ∧ 0<ρ ∧ ρ<1 ∧ ∀(q : ℤ → ℝ) (start : ℤ),start≤0 →
      ∀(H L : ℝ) (T : ℕ),0≤H → 0≤L → (∀n<T,|q (n:ℤ)|≤H*b^n+L) →
      ∀N≤T,max P.natDegree B.natDegree≤N →
      ‖WithLp.toLp 2 (boundaryState P B (retainedRecord start (N:ℤ) q)
        (realRecordResponse (retainedRecord start (N:ℤ) q) c) (N:ℤ))‖≤
      C*ρ^N*(‖WithLp.toLp 2 (boundaryState P B (retainedRecord start 0 q)
        (realRecordResponse (retainedRecord start 0 q) c) 0)‖+H)+C*L := by
  obtain ⟨C,ρ,hC,hρ,hρ1,hstate⟩:=stable_boundary_state_envelope P B hmin c hc a K b ha ha1 hK hcgeom hb hb1
  refine ⟨C,ρ,hC,hρ,hρ1,?_⟩
  intro q start hstart H L T hH hL hq N hNT hN
  rw [retained_state_is_preserved_state,retained_state_is_preserved_state]
  apply hstate (fun t=>if start≤t then q t else 0) (preservedResponse start q c) H L T hH hL
  · intro n
    exact preserved_response_denominator P B q c start hc (n:ℤ)
  · intro n hn
    simpa only [if_pos (show start≤(n:ℤ) from hstart.trans (Int.natCast_nonneg n))] using hq n hn
  · exact hNT
  · exact hN

end GramCov.RecordMeasure
