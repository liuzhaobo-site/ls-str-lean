import Paper.RecordState
import Paper.RecordBounds

set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix MeasureTheory
open scoped BigOperators

theorem preserved_response_uniform_bound (a : ℤ) (q : ℤ → ℝ) (c : ℕ → ℝ)
    (hc : Summable (fun n : ℕ=>|c n|)) (Y : ℝ) (hY : 0≤Y)
    (hq : ∀ t : ℤ,|q t|≤Y) (t : ℤ) :
    |preservedResponse a q c t|≤Y*(∑' n : ℕ,|c n|) := by
  have hh:=actual_record_response_uniform_bound (retainedRecord a (t+1) q) c hc Y hY
    (retained_record_uniform_bound a (t+1) q Y hY hq) t
  rw [retained_response_before_end a (t+1) q c t (by omega)] at hh
  exact hh

theorem preserved_response_before_start (a : ℤ) (q : ℤ → ℝ) (c : ℕ → ℝ) (t : ℤ) (ht : t<a) :
    preservedResponse a q c t=0 := by
  simp only [preservedResponse,Finset.Ico_eq_empty_of_le (show t+1≤a by omega),Finset.sum_empty]

theorem preserved_response_denominator (P B : ℝ[X]) (q : ℤ → ℝ) (c : ℕ → ℝ) (a : ℤ)
    (hc : (B : PowerSeries ℝ)*PowerSeries.mk c=(P : PowerSeries ℝ)) (t : ℤ) :
    GramCov.SourceWeak.polynomialFilter B (preservedResponse a q c) t=
      GramCov.SourceWeak.polynomialFilter P (fun u=>if a≤u then q u else 0) t := by
  let h:=retainedRecord a (t+1) q
  have heq:=actual_record_response_denominator P B h c hc t
  have hleft : GramCov.SourceWeak.polynomialFilter B (realRecordResponse h c) t=
      GramCov.SourceWeak.polynomialFilter B (preservedResponse a q c) t := by
    rw [GramCov.SourceWeak.polynomial_filter_coefficients,GramCov.SourceWeak.polynomial_filter_coefficients]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show realRecordResponse h c (t-(i:ℤ))=preservedResponse a q c (t-(i:ℤ)) from
      retained_response_before_end a (t+1) q c _ (by omega)]
  have hright : GramCov.SourceWeak.polynomialFilter P h t=
      GramCov.SourceWeak.polynomialFilter P (fun u=>if a≤u then q u else 0) t := by
    rw [GramCov.SourceWeak.polynomial_filter_coefficients,GramCov.SourceWeak.polynomial_filter_coefficients]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [h]
    rw [retained_record_apply]
    have hit : t-(i:ℤ)<t+1 :=by omega
    simp only [and_iff_left hit]
  rw [hleft,hright] at heq
  exact heq

/-- Constructs the original D inverse reference, with zero prehistory and a uniform bound, directly from original minimum phase. -/
theorem source_reference_filter_bounded (D : ℝ[X])
    (hD : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z D≠0) :
    ∃ c : ℕ → ℝ,∃ K : ℝ,0≤K ∧ Summable (fun n : ℕ=>|c n|) ∧
      (D : PowerSeries ℝ)*PowerSeries.mk c=1 ∧
      ∀ (R : ℤ → ℝ) (Y : ℝ),0≤Y → (∀ t : ℤ,|R t|≤Y) →
        (∀ t : ℤ,t<0 → preservedResponse 0 R c t=0) ∧
        (∀ n : ℕ,GramCov.SourceWeak.polynomialFilter D (preservedResponse 0 R c) (n:ℤ)=R (n:ℤ)) ∧
        (∀ t : ℤ,|preservedResponse 0 R c t|≤Y*K) := by
  obtain ⟨c,hc,hgeom,hseries⟩:=GramCov.SourceWeak.minimum_phase_rational_real_kernel 1 D hD
  have hlaw:=GramCov.SourceWeak.rational_kernel_formal_series 1 D c hc hD hseries
  let K:=∑' n : ℕ,|c n|
  refine ⟨c,K,tsum_nonneg (fun n=>abs_nonneg _),hc,?_,?_⟩
  · simpa only [Polynomial.coe_one] using hlaw
  · intro R Y hY hR
    refine ⟨fun t ht=>preserved_response_before_start 0 R c t ht,?_,
      fun t=>preserved_response_uniform_bound 0 R c hc Y hY hR t⟩
    intro n
    have hh:=preserved_response_denominator 1 D R c 0 hlaw (n:ℤ)
    simpa only [map_one,Module.End.one_apply,Int.natCast_nonneg,if_true] using hh

theorem preserved_response_initially_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (a t : ℤ) (c : ℕ → ℝ) (R : ℤ → Ω → ℝ)
    (hR : ∀ j : ℤ,StronglyMeasurable (R j)) :
    StronglyMeasurable (fun ω=>preservedResponse a (fun j=>R j ω) c t) := by
  unfold preservedResponse
  have hh:=(Finset.stronglyMeasurable_sum (Finset.Ico a (t+1))
    (fun j hj=>(hR j).mul_const (realCausalCoefficient c (t-j))))
  convert hh using 1
  funext ω
  simp only [Finset.sum_apply]

end GramCov.RecordMeasure
