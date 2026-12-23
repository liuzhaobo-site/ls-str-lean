import Paper.BurstBoundaryStateEnvelope
import Paper.BurstRationalEnvelope
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Polynomial PowerSeries Paper002
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak

-- latex/main.tex:325-329,1034-1055. Fixed stable rational realizations, including all actual kernel columns, share one state envelope.
theorem stable_boundary_family_endpoint {m : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X])
    (hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0) (b : ℝ) (hb : 0<b) (hb1 : b<1) :
    ∃ C ρ : ℝ,0<C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(h : ℤ → ℝ) (y : Fin m → ℤ → ℝ) (H L : ℝ) (T : ℕ),0≤H → 0≤L →
      (∀i (n : ℕ),polynomialFilter B (y i) (n:ℤ)=polynomialFilter (P i) h (n:ℤ)) →
      (∀n<T,|h (n:ℤ)|≤H*b^n+L) → ∀N≤T,(∀i,max (P i).natDegree B.natDegree≤N) →
      ‖WithLp.toLp 2 (fun j : Σi : Fin m,Fin (P i).natDegree ⊕ Fin B.natDegree=>
        boundaryState (P j.1) B h (y j.1) (N:ℤ) j.2)‖≤
      C*ρ^N*(‖WithLp.toLp 2 (fun j : Σi : Fin m,Fin (P i).natDegree ⊕ Fin B.natDegree=>
        boundaryState (P j.1) B h (y j.1) 0 j.2)‖+H)+C*L := by
  classical
  choose c hs hg hseries using fun i : Fin m=>minimum_phase_rational_real_kernel (P i) B hmin
  have hc : ∀i,(B:PowerSeries ℝ)*PowerSeries.mk (c i)=(P i:PowerSeries ℝ):=by
    intro i
    exact rational_kernel_formal_series (P i) B (c i) (hs i) hmin (hseries i)
  obtain ⟨a,K,ha,ha1,hK,hgeom⟩:=actual_rational_family_geometric P B hmin c hc
  choose Cr ρr hCr hρr hρr1 hstate using fun i : Fin m=>
    stable_boundary_state_envelope (P i) B hmin (c i) (hc i) a K b ha ha1 hK.le (hgeom i) hb hb1
  obtain ⟨Kr,ρ,hKr,hρ,hρ1,huniform⟩:=finite_geometric_envelope_constants Cr ρr hCr hρr hρr1
  let C:=((m:ℝ)+1)*Kr
  have hC : 0<C:=mul_pos (by positivity) hKr
  refine ⟨C,ρ,hC,hρ,hρ1,?_⟩
  intro h y H L T hH hL heq hh N hNT hN
  let S:=fun (i : Fin m) (n : ℕ)=>boundaryState (P i) B h (y i) (n:ℤ)
  let I:=‖WithLp.toLp 2 (fun j : Σi : Fin m,Fin (P i).natDegree ⊕ Fin B.natDegree=>S j.1 0 j.2)‖
  have hI : 0≤I:=norm_nonneg _
  have hinit : I^2=∑i : Fin m,‖WithLp.toLp 2 (S i 0)‖^2:=by
    simp only [I,EuclideanSpace.norm_sq_eq,Fintype.sum_sigma]
    rfl
  have hSi (i : Fin m) : ‖WithLp.toLp 2 (S i 0)‖≤I:=by
    have hsingle : ‖WithLp.toLp 2 (S i 0)‖^2≤∑j : Fin m,‖WithLp.toLp 2 (S j 0)‖^2:=
      Finset.single_le_sum (f:=fun j : Fin m=>‖WithLp.toLp 2 (S j 0)‖^2)
        (fun j hj=>sq_nonneg _) (Finset.mem_univ i)
    nlinarith only [hsingle,hinit,norm_nonneg (WithLp.toLp 2 (S i 0)),hI]
  let E:=Kr*ρ^N*(I+H)+Kr*L
  have hE : 0≤E:=by dsimp [E];positivity
  have hrow (i : Fin m) : ‖WithLp.toLp 2 (S i N)‖≤E:=by
    have hi:=hstate i h (y i) H L T hH hL (heq i) hh N hNT (hN i)
    change ‖WithLp.toLp 2 (S i N)‖≤Cr i*ρr i^N*(‖WithLp.toLp 2 (S i 0)‖+H)+Cr i*L at hi
    have hp:=pow_le_pow_left₀ (hρr i).le (huniform i).2 N
    have hm:=mul_le_mul (huniform i).1 hp (pow_nonneg (hρr i).le N) hKr.le
    have hs:=mul_le_mul_of_nonneg_right hm (add_nonneg (norm_nonneg (WithLp.toLp 2 (S i 0))) hH)
    have hb:=mul_le_mul_of_nonneg_left (hSi i) (mul_nonneg hKr.le (pow_nonneg hρ.le N))
    have hl:=mul_le_mul_of_nonneg_right (huniform i).1 hL
    dsimp only [E]
    nlinarith only [hi,hs,hb,hl]
  have hn:=finite_block_norm_bound (fun i : Fin m=>S i N) E hE hrow
  change ‖WithLp.toLp 2 (fun j : Σi : Fin m,Fin (P i).natDegree ⊕ Fin B.natDegree=>S j.1 N j.2)‖≤_
  exact hn.trans_eq (by dsimp [E,C,I,S];simp only [Fintype.card_fin,Nat.cast_zero];ring)

end GramCov.RecordMeasure
