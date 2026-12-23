import Paper.BurstWeakInputEndpoint
import Paper.BurstRetainedRecordEndpoint
import Paper.BurstFiniteEnvelopes
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FrozenTracking
open GramCov.LocalEnergy GramCov.GrowthState GramCov.SourceWeak GramCov.RecordMeasure Paper002.Moment.BurstWindow

-- latex/main.tex:325-329,1034-1055. All actual T rows and weak q lags belong to the same original record state.
theorem source_actual_record_vector_endpoint (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (hA : Ac.natDegree≤p) (hBc : Bc.natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z Bc≠0)
    (P : Fin m → ℝ[X]) (c : Fin m → ℕ → ℝ)
    (hc : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (c i)=(P i:PowerSeries ℝ))
    (a K : ℝ) (ha : 0<a) (ha1 : a<1) (hK : 0≤K)
    (hcgeom : ∀i j,|c i j|≤K*a^j) :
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
  classical
  dsimp only
  obtain ⟨δ,Cq,b,hδ,hCq,hb,hb1,hinput⟩:=source_transition_weak_input_envelope p q truth hB Ac Bc hAc hA hBc
  choose Cr ρr hCr hρr hρr1 hrecord using fun i : Fin m=>
    stable_retained_record_state_envelope (P i) Bc hmin (c i) (hc i) a K b ha ha1 hK (hcgeom i) hb hb1
  obtain ⟨Kr,ar,hKr,har,har1,huniform⟩:=finite_geometric_envelope_constants Cr ρr hCr hρr hρr1
  let ρ:=max b ar
  have hρ : 0<ρ:=hb.trans_le (le_max_left _ _)
  have hρ1 : ρ<1:=max_lt hb1 har1
  obtain ⟨D,hD,hlag⟩:=finite_geometric_lag_bound ρ hρ k
  let U:=1+Kr+Kr*Cq+Cq*D+Cq
  have hU : 0<U:=by dsimp [U];positivity
  have hKrU : Kr≤U:=by dsimp [U];nlinarith [mul_pos hKr hCq,mul_pos hCq hD]
  have hKrqU : Kr*Cq≤U:=by dsimp [U];nlinarith [mul_pos hCq hD]
  have hCqDU : Cq*D≤U:=by dsimp [U];nlinarith [mul_pos hKr hCq]
  have hCqU : Cq≤U:=by dsimp [U];nlinarith [mul_pos hKr hCq,mul_pos hCq hD]
  let card:ℝ:=Fintype.card (ActualRecordStateIndex P Bc k)
  let C:=(card+1)*U
  have hcard : 0≤card:=Nat.cast_nonneg _
  have hC : 0<C:=mul_pos (by linarith) hU
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro s₀ r w T H L start hH hL hstart hphysical hgain hclose hforce N hNT hk hN
  let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
    polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
  let S:=fun (i : Fin m) (n : ℕ)=>boundaryState (P i) Bc
    (fun t=>if start≤t then qsig t else 0) (preservedResponse start qsig (c i)) (n:ℤ)
  let I:=‖WithLp.toLp 2 (actualRecordState P Bc k start 0 qsig c)‖
  have hI : 0≤I:=norm_nonneg _
  have hinit : I^2=‖WithLp.toLp 2 (weakEndState (fun t=>if start≤t then qsig t else 0) 0 k)‖^2+
      ∑i : Fin m,‖WithLp.toLp 2 (S i 0)‖^2:=by
    simp only [I,S,actualRecordState,EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type,Fintype.sum_sigma,
      PiLp.toLp_apply,Sum.elim_inl,Sum.elim_inr,Nat.cast_zero]
  have hSi (i : Fin m) : ‖WithLp.toLp 2 (S i 0)‖≤I:=by
    have hsingle : ‖WithLp.toLp 2 (S i 0)‖^2≤∑j : Fin m,‖WithLp.toLp 2 (S j 0)‖^2:=
      Finset.single_le_sum (f:=fun j : Fin m=>‖WithLp.toLp 2 (S j 0)‖^2)
        (fun j hj=>sq_nonneg _) (Finset.mem_univ i)
    nlinarith only [hsingle,hinit,sq_nonneg ‖WithLp.toLp 2 (weakEndState (fun t=>if start≤t then qsig t else 0) 0 k)‖,
      norm_nonneg (WithLp.toLp 2 (S i 0)),hI]
  let E:=U*ρ^N*(I+H)+U*L
  have hE : 0≤E:=by dsimp [E];positivity
  have hq (n : ℕ) (hn : n<T) : |qsig (n:ℤ)|≤Cq*b^n*H+Cq*L:=hinput s₀ r w T H L hH hL hphysical hgain hclose hforce n hn
  have hrow (i : Fin m) : ‖WithLp.toLp 2 (S i N)‖≤E:=by
    have hh:=hrecord i qsig start hstart (Cq*H) (Cq*L) T
      (mul_nonneg hCq.le hH) (mul_nonneg hCq.le hL)
      (fun n hn=>by have hh:=hq n hn;nlinarith only [hh]) N hNT (hN i)
    rw [retained_state_is_preserved_state,retained_state_is_preserved_state] at hh
    have hp:=pow_le_pow_left₀ (hρr i).le ((huniform i).2.trans (le_max_right b ar)) N
    have hm:=mul_le_mul (huniform i).1 hp (pow_nonneg (hρr i).le N) hKr.le
    have hscale:=mul_le_mul_of_nonneg_right hm (add_nonneg (norm_nonneg (WithLp.toLp 2 (S i 0))) (mul_nonneg hCq.le hH))
    have hscaleI:=mul_le_mul_of_nonneg_left (hSi i) (mul_nonneg hKr.le (pow_nonneg hρ.le N))
    have hscaleUI:=mul_le_mul_of_nonneg_right hKrU (mul_nonneg (pow_nonneg hρ.le N) hI)
    have hscaleUH:=mul_le_mul_of_nonneg_right hKrqU (mul_nonneg (pow_nonneg hρ.le N) hH)
    have hscaleUL:=mul_le_mul_of_nonneg_right hKrqU hL
    have hscaleL:=mul_le_mul_of_nonneg_right (huniform i).1 (mul_nonneg hCq.le hL)
    dsimp only [E]
    change ‖WithLp.toLp 2 (S i N)‖≤Cr i*ρr i^N*(‖WithLp.toLp 2 (S i 0)‖+Cq*H)+Cr i*(Cq*L) at hh
    nlinarith only [hh,hscale,hscaleI,hscaleUI,hscaleUH,hscaleUL,hscaleL]
  have hcoord (j : ActualRecordStateIndex P Bc k) : |actualRecordState P Bc k start (N:ℤ) qsig c j|≤E:=by
    cases j with
    | inl i=>
      have hiN : i.val<N:=lt_of_lt_of_le i.isLt hk
      have hn : (N:ℤ)-(i.val:ℤ)-1=((N-i.val-1:ℕ):ℤ):=by omega
      change |(if start≤(N:ℤ)-(i.val:ℤ)-1 then qsig ((N:ℤ)-(i.val:ℤ)-1) else 0)|≤_
      rw [hn,if_pos (hstart.trans (Int.natCast_nonneg _))]
      have hp : b^(N-i.val-1)≤D*ρ^N:=(pow_le_pow_left₀ hb.le (le_max_left b ar) _).trans (hlag N i.val i.isLt hiN)
      have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hCq.le) hH
      have hscaleH:=mul_le_mul_of_nonneg_right hCqDU (mul_nonneg (pow_nonneg hρ.le N) hH)
      have hscaleL:=mul_le_mul_of_nonneg_right hCqU hL
      have hzero:=mul_nonneg (mul_nonneg hU.le (pow_nonneg hρ.le N)) hI
      dsimp only [E]
      nlinarith only [hq (N-i.val-1) (by omega),hm,hscaleH,hscaleL,hzero]
    | inr j=>
      have hh:=PiLp.norm_apply_le (WithLp.toLp 2 (S j.1 N)) j.2
      exact hh.trans (hrow j.1)
  have hh:=finite_coordinate_norm_bound (actualRecordState P Bc k start (N:ℤ) qsig c) E hE hcoord
  exact hh.trans_eq (by dsimp [E,C,card];ring)

end GramCov.FrozenTracking
