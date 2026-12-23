import Paper.MainAssembly
set_option autoImplicit false
set_option maxHeartbeats 1500000
open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory Topology
namespace GramCov.FirCooling

-- main.tex:297-315,350-366. A fixed conditional chance cannot fail at every sufficiently late eligible time.
theorem frequent_predictable_chances {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (A G : ℕ→Set Ω) (hA : ∀n,MeasurableSet[F n] (A n))
    (hG : ∀n,MeasurableSet[⨆k,F k] (G n))
    (c : ℝ) (hc : 0<c)
    (hp : ∀n,∀ᵐω∂μ,ω∈A n→c≤μ[(G n).indicator (fun _=>(1:ℝ))|F n] ω) :
    ∀ᵐω∂μ,(∃ᶠn in atTop,ω∈A n)→∃ᶠn in atTop,ω∈A n∩G n := by
  classical
  let B:=fun j : ℕ=>{ω | ∀n : ℕ,j≤n→ω∈A n→ω∉G n}
  have hB (j : ℕ) : MeasurableSet[⨆k,F k] (B j):=by
    simp only [B,Set.setOf_forall]
    refine MeasurableSet.iInter fun n=>MeasurableSet.iInter fun hn=>?_
    convert ((le_iSup F n) _ (hA n)).compl.union (hG n).compl using 1
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_compl_iff,imp_iff_not_or]
  have hbound (j n : ℕ) (hn : j≤n) : ∀ᵐω∂μ,ω∈A n→
      μ[(B j).indicator (fun _=>(1:ℝ))|F n] ω≤1-c:=by
    have hD : MeasurableSet (B j):=(iSup_le F.le) _ (hB j)
    have hAn : MeasurableSet (A n):=F.le n _ (hA n)
    have hGn : MeasurableSet (G n):=(iSup_le F.le) _ (hG n)
    have hd : ∀ᵐω∂μ,ω∈A n∩B j→ω∉G n:=
      ae_of_all μ fun ω hω=>hω.2 n hn hω.1
    have hb:=GramCov.conditional_disjoint_sum_le_one (F n) μ (F.le n)
      (A n∩B j) (G n) (hAn.inter hD) hGn hd
    have hi:=condExp_indicator (μ:=μ) ((integrable_const (1:ℝ)).indicator hD) (hA n)
    filter_upwards [hb,hi,hp n] with ω hb hi hp
    intro ha
    have he : μ[(A n∩B j).indicator (fun _=>(1:ℝ))|F n] ω=
        μ[(B j).indicator (fun _=>(1:ℝ))|F n] ω:=by
      simpa only [Set.indicator_indicator,Set.indicator_of_mem ha] using hi
    rw [he] at hb
    linarith [hp ha]
  have hall : ∀ᵐω∂μ,∀j,ω∈B j→¬∃ᶠn in atTop,ω∈A n:=by
    apply ae_all_iff.mpr
    intro j
    have hb : ∀ᵐω∂μ,∀n,j≤n→ω∈A n→
        μ[(B j).indicator (fun _=>(1:ℝ))|F n] ω≤1-c:=by
      apply ae_all_iff.mpr
      intro n
      by_cases hn : j≤n
      · exact (hbound j n hn).mono fun ω hh _=>hh
      · exact ae_of_all μ fun ω hn'=>False.elim (hn hn')
    filter_upwards [GramCov.conditional_indicator_limit μ F (B j) (hB j),hb] with ω hl hb
    intro hω hf
    obtain ⟨times,ht,hAt⟩:=Filter.subseq_forall_of_frequently (x:=fun n : ℕ=>n)
      (p:=fun n=>ω∈A n) tendsto_id hf
    have hlim : Tendsto (fun n=>μ[(B j).indicator (fun _=>(1:ℝ))|F n] ω) atTop (𝓝 1):=by
      simpa only [Set.indicator_of_mem hω] using hl
    have htj : ∀ᶠk in atTop,j≤times k:=ht.eventually (eventually_ge_atTop j)
    have hh : (1:ℝ)≤1-c:=le_of_tendsto_of_tendsto (hlim.comp ht) tendsto_const_nhds
      (htj.mono fun k hk=>hb (times k) hk (hAt k))
    linarith
  filter_upwards [hall] with ω hh
  intro hf
  by_contra hnot
  have he : ∀ᶠn in atTop,ω∉A n∩G n:=Filter.not_frequently.mp hnot
  obtain ⟨j,hj⟩:=eventually_atTop.mp he
  have hBj : ω∈B j:=by
    intro n hn ha hg
    exact hj n hn ⟨ha,hg⟩
  exact hh j hBj hf
end GramCov.FirCooling
