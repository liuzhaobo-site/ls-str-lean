import Paper.BurstBoundaryEnvelope
import Paper.BurstGeometricLags
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Polynomial PowerSeries Paper002
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak

-- latex/main.tex:325-329,1034-1055. Every true input/output lag in the retained stable realization is included.
theorem stable_boundary_state_envelope (P B : ℝ[X])
    (hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (c : ℕ → ℝ) (hc : (B:PowerSeries ℝ)*PowerSeries.mk c=(P:PowerSeries ℝ))
    (a K b : ℝ) (ha : 0<a) (ha1 : a<1) (hK : 0≤K)
    (hcgeom : ∀j : ℕ,|c j|≤K*a^j) (hb : 0<b) (hb1 : b<1) :
    ∃ C ρ : ℝ,0<C ∧ 0<ρ ∧ ρ<1 ∧ ∀(h y : ℤ → ℝ) (H L : ℝ) (T : ℕ),
      0≤H → 0≤L →
      (∀n : ℕ,polynomialFilter B y (n:ℤ)=polynomialFilter P h (n:ℤ)) →
      (∀n<T,|h (n:ℤ)|≤H*b^n+L) → ∀N≤T,max P.natDegree B.natDegree≤N →
      ‖WithLp.toLp 2 (boundaryState P B h y (N:ℤ))‖≤
        C*ρ^N*(‖WithLp.toLp 2 (boundaryState P B h y 0)‖+H)+C*L := by
  obtain ⟨C₀,ρ₀,hC₀,hρ₀,hρ₀1,houtput⟩:=stable_boundary_output_envelope P B hmin c hc a K b ha ha1 hK hcgeom hb hb1
  let ρ:=max b ρ₀
  have hρ : 0<ρ:=hb.trans_le (le_max_left _ _)
  have hρ1 : ρ<1:=max_lt hb1 hρ₀1
  obtain ⟨D,hD,hlag⟩:=finite_geometric_lag_bound ρ hρ (max P.natDegree B.natDegree)
  let Q:=1+D+C₀+C₀*D
  let card:ℝ:=Fintype.card (Fin P.natDegree ⊕ Fin B.natDegree)
  let C:=(card+1)*Q
  have hcard : 0≤card:=Nat.cast_nonneg _
  have hQ : 0<Q:=by dsimp [Q];positivity
  have hC : 0<C:=mul_pos (by linarith) hQ
  have hDQ : D≤Q:=by dsimp [Q];nlinarith [mul_pos hC₀ hD]
  have hCDQ : C₀*D≤Q:=by dsimp [Q];linarith
  have h1Q : 1≤Q:=by dsimp [Q];nlinarith [mul_pos hC₀ hD]
  have hCQ : C₀≤Q:=by dsimp [Q];nlinarith [mul_pos hC₀ hD]
  refine ⟨C,ρ,hC,hρ,hρ1,?_⟩
  intro h y H L T hH hL heq hh N hNT hN
  let I:=‖WithLp.toLp 2 (boundaryState P B h y 0)‖
  have hI : 0≤I:=norm_nonneg _
  let A:=Q*ρ^N*(I+H)+Q*L
  have hA : 0≤A:=by dsimp [A];positivity
  have hcoord (j : Fin P.natDegree ⊕ Fin B.natDegree) :
      |boundaryState P B h y (N:ℤ) j|≤A:=by
    cases j with
    | inl i=>
      have hi : i.val<N:=lt_of_lt_of_le i.isLt ((le_max_left _ _).trans hN)
      have hn : (N:ℤ)-(i.val:ℤ)-1=((N-i.val-1:ℕ):ℤ):=by omega
      change |h ((N:ℤ)-(i.val:ℤ)-1)|≤_
      rw [hn]
      have hp : b^(N-i.val-1)≤D*ρ^N:=(pow_le_pow_left₀ hb.le (le_max_left b ρ₀) _).trans
        (hlag N i.val (i.isLt.trans_le (le_max_left _ _)) hi)
      have ht:=mul_le_mul_of_nonneg_left hp hH
      have hscale:=mul_le_mul_of_nonneg_right hDQ (mul_nonneg (pow_nonneg hρ.le N) (add_nonneg hI hH))
      have hscaleL:=mul_le_mul_of_nonneg_right h1Q hL
      have hzero:=mul_nonneg (mul_nonneg hD.le (pow_nonneg hρ.le N)) hI
      dsimp [A]
      nlinarith only [hh (N-i.val-1) (by omega),ht,hscale,hscaleL,hzero]
    | inr i=>
      have hi : i.val<N:=lt_of_lt_of_le i.isLt ((le_max_right _ _).trans hN)
      have hn : (N:ℤ)-(i.val:ℤ)-1=((N-i.val-1:ℕ):ℤ):=by omega
      change |y ((N:ℤ)-(i.val:ℤ)-1)|≤_
      rw [hn]
      have hp : ρ₀^(N-i.val-1)≤D*ρ^N:=(pow_le_pow_left₀ hρ₀.le (le_max_right b ρ₀) _).trans
        (hlag N i.val (i.isLt.trans_le (le_max_right _ _)) hi)
      have ht:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC₀.le) (add_nonneg hI hH)
      have hscale:=mul_le_mul_of_nonneg_right hCDQ (mul_nonneg (pow_nonneg hρ.le N) (add_nonneg hI hH))
      have hscaleL:=mul_le_mul_of_nonneg_right hCQ hL
      have ho:=houtput h y H L T hH hL heq hh (N-i.val-1) (by omega)
      dsimp [A]
      nlinarith only [ho,ht,hscale,hscaleL]
  have hs : ‖WithLp.toLp 2 (boundaryState P B h y (N:ℤ))‖^2≤card*A^2:=by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _≤∑ _j : Fin P.natDegree ⊕ Fin B.natDegree,A^2:=by
        apply Finset.sum_le_sum
        intro j hj
        change |boundaryState P B h y (N:ℤ) j|^2≤A^2
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
      _=_:=by simp [card]
  have hn : ‖WithLp.toLp 2 (boundaryState P B h y (N:ℤ))‖≤(card+1)*A:=by
    have he : card≤(card+1)^2:=by nlinarith [sq_nonneg card]
    have hm:=mul_le_mul_of_nonneg_right he (sq_nonneg A)
    have hpositive : 0≤(card+1)*A:=mul_nonneg (by linarith) hA
    nlinarith only [hs,hm,norm_nonneg (WithLp.toLp 2 (boundaryState P B h y (N:ℤ))),hpositive]
  exact hn.trans_eq (by dsimp [A,C];ring)

end GramCov.RecordMeasure
