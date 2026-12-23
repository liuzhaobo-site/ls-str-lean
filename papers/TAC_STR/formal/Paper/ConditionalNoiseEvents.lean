import Paper.StoppedNoiseConsequences
import LegacyPaper002.NoiseReplacement

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Set Paper002
open scoped ProbabilityTheory ENNReal BigOperators
namespace GramCov.LocalEnergy

theorem conditional_intersection_variable_lower {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m≤mΩ)
    (E G : Set Ω) (hE : MeasurableSet[mΩ] E) (hG : MeasurableSet[mΩ] G) (a b : Ω→ℝ)
    (h1 : (fun ω=>1-a ω)≤ᵐ[μ]μ[E.indicator (fun _=>(1:ℝ))|m])
    (h2 : (fun ω=>1-b ω)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|m]) :
    (fun ω=>1-(a ω+b ω))≤ᵐ[μ]μ[(E∩G).indicator (fun _=>(1:ℝ))|m] := by
  have iE : Integrable (E.indicator (fun _=>(1:ℝ))) μ := (integrable_const _).indicator hE
  have iG : Integrable (G.indicator (fun _=>(1:ℝ))) μ := (integrable_const _).indicator hG
  have iEG : Integrable ((E∩G).indicator (fun _=>(1:ℝ))) μ := (integrable_const _).indicator (hE.inter hG)
  have hp : (E.indicator (fun _=>(1:ℝ))+G.indicator (fun _=>(1:ℝ)))≤ᵐ[μ]
      ((E∩G).indicator (fun _=>(1:ℝ))+fun _=>1) := ae_of_all μ (fun ω=>by
    by_cases he : ω∈E <;> by_cases hg : ω∈G <;> simp [he,hg])
  have hc := condExp_mono (m:=m) (iE.add iG) (iEG.add (integrable_const (1:ℝ))) hp
  filter_upwards [hc,condExp_add iE iG m,condExp_add iEG (integrable_const (1:ℝ)) m,h1,h2]
    with ω hc he hg h1 h2
  rw [he,hg,condExp_const hm] at hc
  simp only [Pi.add_apply] at hc
  linarith

theorem two_noise_prefix_good_event {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m≤mΩ)
    (f g : ℕ→Ω→ℝ) (Bf Bg : Ω→ℝ)
    (hf : ∀j,Measurable[mΩ] (f j)) (hg : ∀j,Measurable[mΩ] (g j))
    (hpf : μ[({ω | ∃N : ℕ,1<(∑j∈Finset.range N,f j ω)}).indicator (fun _=>(1:ℝ))|m]≤ᵐ[μ]Bf)
    (hpg : μ[({ω | ∃N : ℕ,1<(∑j∈Finset.range N,g j ω)}).indicator (fun _=>(1:ℝ))|m]≤ᵐ[μ]Bg) :
    ∃G : Set Ω,MeasurableSet[mΩ] G ∧
      ((fun ω=>1-(Bf ω+Bg ω))≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|m]) ∧
      ∀ω∈G,∀N : ℕ,(∑j∈Finset.range N,f j ω)≤1 ∧ (∑j∈Finset.range N,g j ω)≤1 := by
  let Ef : Set Ω := {ω | ∃N : ℕ,1<(∑j∈Finset.range N,f j ω)}
  let Eg : Set Ω := {ω | ∃N : ℕ,1<(∑j∈Finset.range N,g j ω)}
  have hEf : MeasurableSet[mΩ] Ef := by
    simp only [Ef,Set.setOf_exists]
    exact MeasurableSet.iUnion (fun N=>measurableSet_lt measurable_const (Finset.measurable_sum _ (fun j _=>hf j)))
  have hEg : MeasurableSet[mΩ] Eg := by
    simp only [Eg,Set.setOf_exists]
    exact MeasurableSet.iUnion (fun N=>measurableSet_lt measurable_const (Finset.measurable_sum _ (fun j _=>hg j)))
  have hfcomp := @Paper002.conditional_complement Ω m mΩ μ _ hm Ef hEf
  have hgcomp := @Paper002.conditional_complement Ω m mΩ μ _ hm Eg hEg
  have hlf : (fun ω=>1-Bf ω)≤ᵐ[μ]μ[Efᶜ.indicator (fun _=>(1:ℝ))|m] := by
    filter_upwards [hfcomp,hpf] with ω he hp
    rw [he]
    linarith
  have hlg : (fun ω=>1-Bg ω)≤ᵐ[μ]μ[Egᶜ.indicator (fun _=>(1:ℝ))|m] := by
    filter_upwards [hgcomp,hpg] with ω he hp
    rw [he]
    linarith
  refine ⟨Efᶜ∩Egᶜ,hEf.compl.inter hEg.compl,
    @conditional_intersection_variable_lower Ω mΩ μ _ m hm _ _ hEf.compl hEg.compl Bf Bg hlf hlg,?_⟩
  intro ω hω N
  constructor
  · exact le_of_not_gt (fun h=>hω.1 ⟨N,h⟩)
  · exact le_of_not_gt (fun h=>hω.2 ⟨N,h⟩)

theorem summable_of_good_prefix_bound (f : ℕ→ℝ) (hf : Summable f)
    (hprefix : ∀N : ℕ,(∑j∈Finset.range N,f j)≤1) : (∑'j,f j)≤1 :=
  hf.tsum_le_of_sum_range_le hprefix

end GramCov.LocalEnergy
