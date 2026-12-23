import Paper.RecordApplication

set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix
open scoped BigOperators

noncomputable def realCausalCoefficient (c : ℕ → ℝ) (n : ℤ) : ℝ :=
  if 0≤n then c n.toNat else 0

theorem rational_kernel_integer_recurrence (P B : ℝ[X]) (c : ℕ → ℝ)
    (hc : (B : PowerSeries ℝ)*PowerSeries.mk c=(P : PowerSeries ℝ)) (n : ℤ) :
    (∑ k∈Finset.range (B.natDegree+1),B.coeff k*realCausalCoefficient c (n-(k:ℤ)))=
      realCausalCoefficient P.coeff n := by
  by_cases hn : 0≤n
  · have hh:=congrArg (PowerSeries.coeff n.toNat) hc
    rw [GramCov.SourceWeak.finite_polynomial_series_coefficient] at hh
    simp only [Polynomial.coeff_coe,PowerSeries.coeff_mk] at hh
    rw [realCausalCoefficient,if_pos hn]
    rw [←hh]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hkn : k≤n.toNat
    · have hpos : 0≤n-(k:ℤ) := by omega
      have hnat : (n-(k:ℤ)).toNat=n.toNat-k :=by omega
      simp only [realCausalCoefficient,if_pos hpos,if_pos hkn,hnat]
    · have hneg : ¬0≤n-(k:ℤ) := by omega
      simp only [realCausalCoefficient,if_neg hneg,if_neg hkn,mul_zero]
  · rw [realCausalCoefficient,if_neg hn]
    apply Finset.sum_eq_zero
    intro k hk
    have hneg : ¬0≤n-(k:ℤ) := by omega
    simp only [realCausalCoefficient,if_neg hneg,mul_zero]

theorem finite_record_polynomial_convolution (P : ℝ[X]) (h : ℤ →₀ ℝ) (t : ℤ) :
    (∑ l∈h.support,h l*realCausalCoefficient P.coeff (t-l))=
      ∑ k∈Finset.range (P.natDegree+1),P.coeff k*h (t-(k:ℤ)) := by
  classical
  have hnonneg (l : ℤ) (hn : h l*realCausalCoefficient P.coeff (t-l)≠0) : 0≤t-l := by
    by_contra hh
    exact hn (by simp only [realCausalCoefficient,if_neg hh,mul_zero])
  apply Finset.sum_bij_ne_zero (fun l hl hn=>(t-l).toNat)
  · intro l hl hn
    have hp : P.coeff (t-l).toNat≠0 := by
      intro hh
      exact hn (by simp only [realCausalCoefficient,if_pos (hnonneg l hn),hh,mul_zero])
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hp))
  · intro l hl hln r hr hrn he
    have h1:=hnonneg l hln
    have h2:=hnonneg r hrn
    omega
  · intro k hk hkn
    have hk0 : P.coeff k≠0 := (mul_ne_zero_iff.mp hkn).1
    have hl0 : h (t-(k:ℤ))≠0 := (mul_ne_zero_iff.mp hkn).2
    have hl : t-(t-(k:ℤ))=(k:ℤ) := by omega
    have hne : h (t-(k:ℤ))*realCausalCoefficient P.coeff (t-(t-(k:ℤ)))≠0 := by
      rw [hl]
      simp only [realCausalCoefficient,Int.natCast_nonneg,if_true,Int.toNat_natCast]
      exact mul_ne_zero hl0 hk0
    refine ⟨t-(k:ℤ),Finsupp.mem_support_iff.mpr hl0,hne,?_⟩
    omega
  · intro l hl hn
    have hpos:=hnonneg l hn
    have he : t-(((t-l).toNat:ℕ):ℤ)=l :=by omega
    simp only [realCausalCoefficient,if_pos hpos,he,mul_comm]

theorem actual_record_response_denominator (P B : ℝ[X]) (h : ℤ →₀ ℝ) (c : ℕ → ℝ)
    (hc : (B : PowerSeries ℝ)*PowerSeries.mk c=(P : PowerSeries ℝ)) (t : ℤ) :
    GramCov.SourceWeak.polynomialFilter B (realRecordResponse h c) t=
      GramCov.SourceWeak.polynomialFilter P h t := by
  rw [GramCov.SourceWeak.polynomial_filter_coefficients,
    GramCov.SourceWeak.polynomial_filter_coefficients]
  simp only [realRecordResponse,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ l∈h.support,h l*(∑ k∈Finset.range (B.natDegree+1),
        B.coeff k*realCausalCoefficient c ((t-l)-(k:ℤ))) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have he : t-(k:ℤ)-l=(t-l)-(k:ℤ) := by omega
      simp only [he,realCausalCoefficient]
      ring
    _ = ∑ l∈h.support,h l*realCausalCoefficient P.coeff (t-l) := by
      simp_rw [rational_kernel_integer_recurrence P B c hc]
    _ = _ :=finite_record_polynomial_convolution P h t

end GramCov.RecordMeasure
