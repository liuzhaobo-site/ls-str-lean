import Paper.GlobalAssembly
set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Asymptotics Set
open scoped ProbabilityTheory Topology BigOperators
namespace GramCov.FirCooling

theorem measurable_bigO_nat {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ→Ω→ℝ) (hf : ∀n,Measurable (f n)) :
    MeasurableSet {ω | (fun n=>f n ω)=O[atTop] (fun n=>(n:ℝ))} := by
  have heq : {ω | (fun n=>f n ω)=O[atTop] (fun n=>(n:ℝ))}=
      ⋃K : ℕ,⋃N : ℕ,⋂n : ℕ,{ω | N≤n→‖f n ω‖≤(K:ℝ)*‖(n:ℝ)‖}:=by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion,mem_iInter]
    constructor
    · intro hh
      obtain ⟨c,hc⟩:=isBigO_iff.mp hh
      obtain ⟨K,hK⟩:=exists_nat_ge c
      obtain ⟨N,hN⟩:=eventually_atTop.mp hc
      exact ⟨K,N,fun n hn=>(hN n hn).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))⟩
    · rintro ⟨K,N,hN⟩
      exact IsBigO.of_bound K (eventually_atTop.mpr ⟨N,hN⟩)
  rw [heq]
  refine MeasurableSet.iUnion fun K=>MeasurableSet.iUnion fun N=>MeasurableSet.iInter fun n=>?_
  by_cases hn : N≤n
  · simpa only [hn,true_implies] using measurableSet_le (hf n).norm measurable_const
  · simp only [hn,false_implies,Set.setOf_true,MeasurableSet.univ]

theorem conditional_failure_of_ae_good {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (Bad Fail : Set Ω)
    (hBad : MeasurableSet[mΩ] Bad) (hFail : MeasurableSet[mΩ] Fail)
    (hgood : ∀ᵐω∂μ,ω∉Bad→ω∉Fail) :
    μ[Fail.indicator (fun _=>(1:ℝ))|m]≤ᵐ[μ]μ[Bad.indicator (fun _=>(1:ℝ))|m] := by
  have hs : Fail.indicator (fun _=>(1:ℝ))≤ᵐ[μ]Bad.indicator (fun _=>(1:ℝ)):=by
    filter_upwards [hgood] with ω hg
    by_cases hb : ω∈Bad
    · by_cases hf : ω∈Fail
      · simp only [Set.indicator_of_mem hb,Set.indicator_of_mem hf,le_refl]
      · simp only [Set.indicator_of_mem hb,Set.indicator_of_notMem hf];norm_num
    · have hf : ω∉Fail:=hg hb
      simp only [Set.indicator_of_notMem hb,Set.indicator_of_notMem hf,le_refl]
  exact condExp_mono ((integrable_const _).indicator hFail) ((integrable_const _).indicator hBad) hs
end GramCov.FirCooling
