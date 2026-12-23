import Paper.BurstKernelHomogeneous
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial PowerSeries Paper002
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak

noncomputable def futureFilterResponse (c : ℕ → ℝ) (h : ℤ → ℝ) : ℤ → ℝ:=
  fun t=>if 0≤t then PowerSeries.coeff t.toNat (PowerSeries.mk c*PowerSeries.mk (fun n : ℕ=>h (n:ℤ))) else 0

theorem future_filter_denominator (P B : ℝ[X]) (c : ℕ → ℝ)
    (hc : (B:PowerSeries ℝ)*PowerSeries.mk c=(P:PowerSeries ℝ)) (h : ℤ → ℝ) (n : ℕ) :
    polynomialFilter B (futureFilterResponse c h) (n:ℤ)=
      polynomialFilter P (nonnegativeHistory h) (n:ℤ) := by
  have he : PowerSeries.mk (fun j : ℕ=>futureFilterResponse c h (j:ℤ))=
      PowerSeries.mk c*PowerSeries.mk (fun j : ℕ=>h (j:ℤ)):=by
    ext j
    simp only [PowerSeries.coeff_mk,futureFilterResponse,Int.natCast_nonneg,if_true,Int.toNat_natCast]
  have hn : nonnegativeHistory (futureFilterResponse c h)=futureFilterResponse c h:=by
    funext t
    simp only [nonnegativeHistory,futureFilterResponse]
    split_ifs <;> rfl
  rw [←hn,nonnegative_history_filter,he,←mul_assoc,hc,←nonnegative_history_filter]

-- latex/main.tex:1034-1055. A fixed stable retained filter has a true geometric initial-state term and its actual future forcing.
theorem stable_boundary_output_endpoint (P B : ℝ[X])
    (hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0) :
    ∃ C ρ : ℝ,0<C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(c : ℕ → ℝ),(B:PowerSeries ℝ)*PowerSeries.mk c=(P:PowerSeries ℝ) →
      ∀(h y : ℤ → ℝ),(∀n : ℕ,polynomialFilter B y (n:ℤ)=polynomialFilter P h (n:ℤ)) →
      ∀n : ℕ,|y (n:ℤ)|≤C*ρ^n*‖WithLp.toLp 2 (boundaryState P B h y 0)‖+
        |∑j∈Finset.range (n+1),c j*h ((n-j:ℕ):ℤ)| := by
  obtain ⟨C,ρ,hC,hρ,hρ1,hbound⟩:=rational_homogeneous_boundary_geometric P B hmin
  refine ⟨C,ρ,hC,hρ,hρ1,?_⟩
  intro c hc h y heq n
  let f:=futureFilterResponse c h
  have hsplit : h=nonnegativeHistory h+negativeHistory h:=by
    funext t
    simp only [nonnegativeHistory,negativeHistory,Pi.add_apply]
    by_cases ht : 0≤t
    · rw [if_pos ht,if_neg (by omega),add_zero]
    · rw [if_neg ht,if_pos (by omega),zero_add]
  have hhom (j : ℕ) : polynomialFilter B (y-f) (j:ℤ)=polynomialFilter P (negativeHistory h) (j:ℤ):=by
    rw [map_sub,Pi.sub_apply,heq j,future_filter_denominator P B c hc]
    conv_lhs=>arg 1;rw [hsplit,map_add,Pi.add_apply]
    ring
  have hstate : boundaryState P B (negativeHistory h) (y-f) 0=boundaryState P B h y 0:=by
    ext j
    cases j with
    | inl i=>simp only [boundaryState,zero_sub,negativeHistory,if_pos (by omega : -(i.val:ℤ)-1<0)]
    | inr i=>simp only [boundaryState,Pi.sub_apply,f,futureFilterResponse,zero_sub,
        if_neg (by omega : ¬0≤-(i.val:ℤ)-1),sub_zero]
  have hb:=hbound (negativeHistory h) (y-f)
    (fun j=>by simp only [negativeHistory,if_neg (by omega : ¬(j:ℤ)<0)]) hhom n
  rw [hstate] at hb
  have he : f (n:ℤ)=∑j∈Finset.range (n+1),c j*h ((n-j:ℕ):ℤ):=by
    simp only [f,futureFilterResponse,Int.natCast_nonneg,if_true,Int.toNat_natCast,
      PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,PowerSeries.coeff_mk]
  have ha : |y (n:ℤ)|≤|y (n:ℤ)-f (n:ℤ)|+|f (n:ℤ)|:=by
    simpa only [sub_add_cancel] using abs_add_le (y (n:ℤ)-f (n:ℤ)) (f (n:ℤ))
  exact ha.trans ((add_le_add_right hb _).trans_eq (by rw [he]))

end GramCov.RecordMeasure
