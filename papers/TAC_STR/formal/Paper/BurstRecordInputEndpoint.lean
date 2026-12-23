import Paper.BurstBoundaryFamilyEndpoint
import Paper.BurstFiniteEnvelopes
import Paper.BurstGeometricLags
import Paper.RecordReference
import Paper.RecordStateEnergy
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Real Matrix Polynomial PowerSeries Paper002
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak

-- latex/main.tex:325-329,1034-1055. Same actual record, all rows and weak lags, with only its true finite future forcing envelope.
theorem actual_record_state_input_envelope {m : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X]) (k : ℕ)
    (hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (c : Fin m → ℕ → ℝ) (hc : ∀i,(B:PowerSeries ℝ)*PowerSeries.mk (c i)=(P i:PowerSeries ℝ))
    (b : ℝ) (hb : 0<b) (hb1 : b<1) :
    ∃C ρ : ℝ,0<C ∧ 0<ρ ∧ ρ<1 ∧ ∀(q : ℤ → ℝ) (start : ℤ) (H L : ℝ) (T : ℕ),
      start≤0 → 0≤H → 0≤L → (∀n<T,|q (n:ℤ)|≤H*b^n+L) →
      ∀N≤T,k≤N → (∀i,max (P i).natDegree B.natDegree≤N) →
      ‖WithLp.toLp 2 (actualRecordState P B k start (N:ℤ) q c)‖≤
        C*ρ^N*(‖WithLp.toLp 2 (actualRecordState P B k start 0 q c)‖+H)+C*L := by
  obtain ⟨Cf,ρf,hCf,hρf,hρf1,hfamily⟩:=stable_boundary_family_endpoint P B hmin b hb hb1
  let ρ:=max b ρf
  have hρ : 0<ρ:=hb.trans_le (le_max_left _ _)
  have hρ1 : ρ<1:=max_lt hb1 hρf1
  obtain ⟨D,hD,hlag⟩:=finite_geometric_lag_bound ρ hρ k
  let d:ℝ:=(k:ℝ)+1
  have hd : 0<d:=by dsimp [d];positivity
  let C:=1+Cf+d*D+d
  have hC : 0<C:=by dsimp [C];positivity
  refine ⟨C,ρ,hC,hρ,hρ1,?_⟩
  intro q start hH hL T hstart hH0 hL0 hq N hNT hk hN
  let H:=hH
  let L:=hL
  let h:=fun t : ℤ=>if start≤t then q t else 0
  let rows:=fun n : ℕ=>fun j : Σi : Fin m,Fin (P i).natDegree ⊕ Fin B.natDegree=>
    boundaryState (P j.1) B h (preservedResponse start q (c j.1)) (n:ℤ) j.2
  let weak:=fun n : ℕ=>weakEndState h (n:ℤ) k
  let I:=‖WithLp.toLp 2 (actualRecordState P B k start 0 q c)‖
  have hI : 0≤I:=norm_nonneg _
  have heq (n : ℕ) : ‖WithLp.toLp 2 (actualRecordState P B k start (n:ℤ) q c)‖^2=
      ‖WithLp.toLp 2 (weak n)‖^2+‖WithLp.toLp 2 (rows n)‖^2:=by
    exact GramCov.euclidean_sum_norm_sq _ _
  have hi : ‖WithLp.toLp 2 (rows 0)‖≤I:=by
    have hh:=heq 0
    change I^2=_ at hh
    nlinarith only [hh,sq_nonneg ‖WithLp.toLp 2 (weak 0)‖,hI,norm_nonneg (WithLp.toLp 2 (rows 0))]
  have hf:=hfamily h (fun i=>preservedResponse start q (c i)) H L T hH0 hL0
    (fun i n=>preserved_response_denominator (P i) B q (c i) start (hc i) (n:ℤ))
    (fun n hn=>by simpa only [h,if_pos (hstart.trans (Int.natCast_nonneg n))] using hq n hn)
    N hNT hN
  change ‖WithLp.toLp 2 (rows N)‖≤Cf*ρf^N*(‖WithLp.toLp 2 (rows 0)‖+H)+Cf*L at hf
  have hp:=pow_le_pow_left₀ hρf.le (le_max_right b ρf) N
  have hpf:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hCf.le)
    (add_nonneg (norm_nonneg (WithLp.toLp 2 (rows 0))) hH0)
  have hpi:=mul_le_mul_of_nonneg_left hi (mul_nonneg hCf.le (pow_nonneg hρ.le N))
  let Ew:=D*ρ^N*H+L
  have hEw : 0≤Ew:=by dsimp [Ew];positivity
  have hw : ‖WithLp.toLp 2 (weak N)‖≤d*Ew:=by
    have hcoords : ∀i : Fin k,|weak N i|≤Ew:=by
      intro i
      have hiN : i.val<N:=lt_of_lt_of_le i.isLt hk
      have hn : (N:ℤ)-(i.val:ℤ)-1=((N-i.val-1:ℕ):ℤ):=by omega
      change |(if start≤(N:ℤ)-(i.val:ℤ)-1 then q ((N:ℤ)-(i.val:ℤ)-1) else 0)|≤_
      rw [hn,if_pos (hstart.trans (Int.natCast_nonneg _))]
      have hp : b^(N-i.val-1)≤D*ρ^N:=(pow_le_pow_left₀ hb.le (le_max_left b ρf) _).trans (hlag N i.val i.isLt hiN)
      have hm:=mul_le_mul_of_nonneg_left hp hH0
      dsimp only [Ew]
      nlinarith only [hq (N-i.val-1) (by omega),hm]
    simpa only [Fintype.card_fin,d] using finite_coordinate_norm_bound (weak N) Ew hEw hcoords
  have hfull : ‖WithLp.toLp 2 (actualRecordState P B k start (N:ℤ) q c)‖≤
      ‖WithLp.toLp 2 (weak N)‖+‖WithLp.toLp 2 (rows N)‖:=by
    have hh:=heq N
    have hp:=mul_nonneg (norm_nonneg (WithLp.toLp 2 (weak N))) (norm_nonneg (WithLp.toLp 2 (rows N)))
    nlinarith only [hh,hp,norm_nonneg (WithLp.toLp 2 (weak N)),norm_nonneg (WithLp.toLp 2 (rows N)),
      norm_nonneg (WithLp.toLp 2 (actualRecordState P B k start (N:ℤ) q c))]
  have hcI : Cf≤C:=by dsimp [C];nlinarith [mul_pos hd hD]
  have hcH : Cf+d*D≤C:=by dsimp [C];linarith
  have hcL : Cf+d≤C:=by dsimp [C];nlinarith [mul_pos hd hD]
  have hIscale:=mul_le_mul_of_nonneg_right hcI (mul_nonneg (pow_nonneg hρ.le N) hI)
  have hHscale:=mul_le_mul_of_nonneg_right hcH (mul_nonneg (pow_nonneg hρ.le N) hH0)
  have hLscale:=mul_le_mul_of_nonneg_right hcL hL0
  dsimp only [Ew] at hw
  nlinarith only [hf,hpf,hpi,hw,hfull,hIscale,hHscale,hLscale]

end GramCov.RecordMeasure
