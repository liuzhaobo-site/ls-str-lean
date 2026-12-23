import Paper.PhysicalRecord
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Set
open GramCov.SourceWeak GramCov.RecordMeasure
open scoped BigOperators
namespace GramCov.InitialTransient

noncomputable def transferHistoryPolynomial (B P N : ℝ[X]) (f q w r : ℤ→ℝ) : ℝ[X]:=
  initialHistoryPolynomial P q-initialHistoryPolynomial N w-initialHistoryPolynomial N r-initialHistoryPolynomial B f

-- main.tex:234,230. The actual polynomial correction reads only negative histories.
theorem initial_history_polynomial_past (B : ℝ[X]) (f g : ℤ→ℝ) (h : ∀t : ℤ,t<0→f t=g t) :
    initialHistoryPolynomial B f=initialHistoryPolynomial B g := by
  have he : negativeHistory f=negativeHistory g:=by
    funext t
    simp only [negativeHistory]
    by_cases ht : t<0
    · rw [if_pos ht,if_pos ht,h t ht]
    · rw [if_neg ht,if_neg ht]
  simp only [initialHistoryPolynomial,he]

theorem polynomial_filter_past (B : ℝ[X]) (f g : ℤ→ℝ) (h : ∀t : ℤ,t<0→f t=g t)
    (t : ℤ) (ht : t<0) : polynomialFilter B f t=polynomialFilter B g t := by
  simp only [polynomial_filter_coefficients]
  apply Finset.sum_congr rfl
  intro j hj
  rw [h _ (by omega)]

theorem preserved_response_past (a : ℤ) (c : ℕ→ℝ) (q q' : ℤ→ℝ)
    (h : ∀t : ℤ,t<0→q t=q' t) (t : ℤ) (ht : t<0) :
    preservedResponse a q c t=preservedResponse a q' c t := by
  unfold preservedResponse
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (by have hh:=Finset.mem_Ico.mp hj;omega)]

theorem transfer_history_polynomial_past (B P N : ℝ[X]) (f q w r f' q' w' r' : ℤ→ℝ)
    (hf : ∀t : ℤ,t<0→f t=f' t) (hq : ∀t : ℤ,t<0→q t=q' t)
    (hw : ∀t : ℤ,t<0→w t=w' t) (hr : ∀t : ℤ,t<0→ r t=r' t) :
    transferHistoryPolynomial B P N f q w r=transferHistoryPolynomial B P N f' q' w' r' := by
  simp only [transferHistoryPolynomial,initial_history_polynomial_past P q q' hq,
    initial_history_polynomial_past N w w' hw,initial_history_polynomial_past N r r' hr,
    initial_history_polynomial_past B f f' hf]

-- The correction here is explicit; no arbitrary polynomial witness is chosen.
theorem rational_transfer_explicit_history (B P N : ℝ[X]) (c : ℕ→ℝ) (f q w r : ℤ→ℝ)
    (hinv : (B:PowerSeries ℝ)*PowerSeries.mk c=1)
    (hr : ∀n : ℕ,r (n:ℤ)=0)
    (heq : ∀n : ℕ,polynomialFilter B f (n:ℤ)=polynomialFilter P q (n:ℤ)-polynomialFilter N w (n:ℤ)-polynomialFilter N r (n:ℤ)) :
    PowerSeries.mk (fun n : ℕ=>f (n:ℤ))=PowerSeries.mk c*
      ((P:PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ=>q (n:ℤ))-
        (N:PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ=>w (n:ℤ))+(transferHistoryPolynomial B P N f q w r:PowerSeries ℝ)) := by
  have hh : (B:PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ=>f (n:ℤ))=
      (P:PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ=>q (n:ℤ))-
        (N:PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ=>w (n:ℤ))+(transferHistoryPolynomial B P N f q w r:PowerSeries ℝ):=by
    ext n
    have hp:=full_history_filter P q n
    have hn:=full_history_filter N w n
    have hb:=full_history_filter B f n
    have hh:=heq n
    rw [past_residual_filter N r hr n,hp,hn,hb] at hh
    simp only [map_add,map_sub,Polynomial.coeff_coe,transferHistoryPolynomial,Polynomial.coeff_sub]
    linarith
  rw [←hh,←mul_assoc,mul_comm (PowerSeries.mk c) (B:PowerSeries ℝ),hinv,one_mul]

noncomputable def recordHistoryPolynomial (B P N : ℝ[X]) (a : ℤ) (cP : ℕ→ℝ)
    (f q w r : ℤ→ℝ) : ℝ[X]:=
  transferHistoryPolynomial B P N f q w r-
    transferHistoryPolynomial B P 0 (preservedResponse a q cP) (fun t=>if a≤t then q t else 0) 0 0

theorem record_history_polynomial_past (B P N : ℝ[X]) (a : ℤ) (cP : ℕ→ℝ) (f q w r f' q' w' r' : ℤ→ℝ)
    (hf : ∀t : ℤ,t<0→f t=f' t) (hq : ∀t : ℤ,t<0→q t=q' t)
    (hw : ∀t : ℤ,t<0→w t=w' t) (hr : ∀t : ℤ,t<0→ r t=r' t) :
    recordHistoryPolynomial B P N a cP f q w r=recordHistoryPolynomial B P N a cP f' q' w' r' := by
  unfold recordHistoryPolynomial
  congr 1
  · exact transfer_history_polynomial_past B P N _ _ _ _ _ _ _ _ hf hq hw hr
  · apply transfer_history_polynomial_past B P 0
    · exact preserved_response_past a cP q q' hq
    · intro t ht
      split_ifs <;> simp_all
    · intro t ht;rfl
    · intro t ht;rfl

theorem record_transient_explicit_history (B P N : ℝ[X]) (cinv cP : ℕ→ℝ)
    (hinv : (B:PowerSeries ℝ)*PowerSeries.mk cinv=1)
    (hP : (B:PowerSeries ℝ)*PowerSeries.mk cP=(P:PowerSeries ℝ))
    (a : ℤ) (ha : a≤0) (f q w r : ℤ→ℝ) (hr : ∀n : ℕ,r (n:ℤ)=0)
    (heq : ∀n : ℕ,polynomialFilter B f (n:ℤ)=polynomialFilter P q (n:ℤ)-polynomialFilter N w (n:ℤ)-polynomialFilter N r (n:ℤ)) :
    ∀n : ℕ,f (n:ℤ)=
      -PowerSeries.coeff n (PowerSeries.mk cinv*((N:PowerSeries ℝ)*PowerSeries.mk (fun j : ℕ=>w (j:ℤ))))+
      preservedResponse a q cP (n:ℤ)+
      PowerSeries.coeff n (PowerSeries.mk cinv*(recordHistoryPolynomial B P N a cP f q w r:PowerSeries ℝ)) := by
  have hx:=rational_transfer_explicit_history B P N cinv f q w r hinv hr heq
  let qlow:=fun t : ℤ=>if a≤t then q t else 0
  have hy:=rational_transfer_explicit_history B P 0 cinv (preservedResponse a q cP) qlow 0 0 hinv
    (fun _=>rfl) (fun n=>by
      rw [preserved_response_denominator P B q cP a hP]
      simp only [map_zero,LinearMap.zero_apply,Pi.zero_apply,sub_zero]
      rfl)
  have hq : PowerSeries.mk (fun n : ℕ=>qlow (n:ℤ))=PowerSeries.mk (fun n : ℕ=>q (n:ℤ)):=by
    ext n
    simp only [PowerSeries.coeff_mk,qlow,if_pos (ha.trans (Int.natCast_nonneg n))]
  rw [hq] at hy
  simp only [Polynomial.coe_zero,map_zero,zero_mul,sub_zero] at hy
  intro n
  have hx':=congrArg (PowerSeries.coeff n) hx
  have hy':=congrArg (PowerSeries.coeff n) hy
  simp only [PowerSeries.coeff_mk,recordHistoryPolynomial,qlow,Polynomial.coe_sub,map_add,map_sub,mul_add,mul_sub] at hx' hy' ⊢
  linarith
end GramCov.InitialTransient

namespace GramCov.InitialTransient
open Real Matrix Polynomial PowerSeries GramCov.SourceWeak GramCov.RecordMeasure
open scoped BigOperators

theorem record_transient_same_past (B P N : ℝ[X]) (cinv cP : ℕ→ℝ)
    (hinv : (B:PowerSeries ℝ)*PowerSeries.mk cinv=1)
    (hP : (B:PowerSeries ℝ)*PowerSeries.mk cP=(P:PowerSeries ℝ))
    (a : ℤ) (ha : a≤0) (f q w r f' q' w' r' : ℤ→ℝ)
    (hf : ∀t : ℤ,t<0→f t=f' t) (hq : ∀t : ℤ,t<0→q t=q' t)
    (hw : ∀t : ℤ,t<0→w t=w' t) (hrpast : ∀t : ℤ,t<0→ r t=r' t)
    (hr : ∀n : ℕ,r (n:ℤ)=0) (hr' : ∀n : ℕ,r' (n:ℤ)=0)
    (heq : ∀n : ℕ,polynomialFilter B f (n:ℤ)=polynomialFilter P q (n:ℤ)-polynomialFilter N w (n:ℤ)-polynomialFilter N r (n:ℤ))
    (heq' : ∀n : ℕ,polynomialFilter B f' (n:ℤ)=polynomialFilter P q' (n:ℤ)-polynomialFilter N w' (n:ℤ)-polynomialFilter N r' (n:ℤ)) :
    ∀n : ℕ,f (n:ℤ)+PowerSeries.coeff n (PowerSeries.mk cinv*((N:PowerSeries ℝ)*PowerSeries.mk (fun j : ℕ=>w (j:ℤ))))-
      preservedResponse a q cP (n:ℤ)=
      f' (n:ℤ)+PowerSeries.coeff n (PowerSeries.mk cinv*((N:PowerSeries ℝ)*PowerSeries.mk (fun j : ℕ=>w' (j:ℤ))))-
      preservedResponse a q' cP (n:ℤ) := by
  have hx:=record_transient_explicit_history B P N cinv cP hinv hP a ha f q w r hr heq
  have hy:=record_transient_explicit_history B P N cinv cP hinv hP a ha f' q' w' r' hr' heq'
  have hE:=record_history_polynomial_past B P N a cP f q w r f' q' w' r' hf hq hw hrpast
  intro n
  have hh:=hx n
  have hh':=hy n
  rw [hE] at hh
  linarith
end GramCov.InitialTransient
