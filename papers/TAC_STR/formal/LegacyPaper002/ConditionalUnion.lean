import LegacyPaper002.ScalarCapture
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace Paper002.Moment

theorem conditional_union_bound {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E : ℕ → Set Ω) (hE : ∀ j, MeasurableSet (E j)) (a : ℕ → Ω → ℝ) (B : Ω → ℝ)
    (ha : ∀ j, Integrable (a j) μ) (hB : Integrable B μ) (hBm : StronglyMeasurable[m] B)
    (hbound : ∀ j, μ[(E j).indicator (fun _ => (1:ℝ)) | m] ≤ᵐ[μ] a j)
    (hprefix : ∀ N ω, ∑ j ∈ Finset.range N, a j ω ≤ B ω) :
    μ[(⋃ j, E j).indicator (fun _ => (1:ℝ)) | m] ≤ᵐ[μ] B := by
  have hU : MeasurableSet (⋃ j, E j) := MeasurableSet.iUnion hE
  apply ae_le_from_subsigma_integrals (mΩ:=mΩ) m μ hm _ _ integrable_condExp hB stronglyMeasurable_condExp hBm
  intro A hAm
  have hA : MeasurableSet A := hm A hAm
  rw [setIntegral_condExp hm ((integrable_const (1:ℝ)).indicator hU) hAm]
  let U : ℕ → Set Ω := fun N => ⋃ j ∈ Finset.range N, E j
  have hUm (N : ℕ) : MeasurableSet (U N) := by
    apply MeasurableSet.iUnion
    intro j
    apply MeasurableSet.iUnion
    intro _
    exact hE j
  have hUp (N : ℕ) (ω : Ω) : (U N).indicator (fun _ => (1:ℝ)) ω ≤
      ∑ j ∈ Finset.range N, (E j).indicator (fun _ => (1:ℝ)) ω := by
    by_cases hu : ω ∈ U N
    · rw [Set.indicator_of_mem hu]
      obtain ⟨j,hj,hmem⟩ := (show ∃ j, j ∈ Finset.range N ∧ ω ∈ E j by simpa only [U,Set.mem_iUnion,exists_prop] using hu)
      have hs : (E j).indicator (fun _ => (1:ℝ)) ω ≤ ∑ i ∈ Finset.range N, (E i).indicator (fun _ => (1:ℝ)) ω := Finset.single_le_sum (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
        (show j ∈ Finset.range N from hj)
      simpa only [Set.indicator_of_mem hmem] using hs
    · rw [Set.indicator_of_notMem hu]
      exact Finset.sum_nonneg (fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have hi (N : ℕ) : ∫ ω in A, (U N).indicator (fun _ => (1:ℝ)) ω ∂μ ≤ ∫ ω in A, B ω ∂μ := by
    have hfirst := integral_mono_ae (μ:=μ.restrict A) (((integrable_const (1:ℝ)).indicator (hUm N)).integrableOn)
      ((integrable_finset_sum (μ:=μ) (Finset.range N) (fun j _ => (integrable_const (μ:=μ) (1:ℝ)).indicator (hE j))).integrableOn)
      (Eventually.of_forall (hUp N))
    have hsecond : (∑ j ∈ Finset.range N, ∫ ω in A, (E j).indicator (fun _ => (1:ℝ)) ω ∂μ) ≤
        ∑ j ∈ Finset.range N, ∫ ω in A, a j ω ∂μ := Finset.sum_le_sum (s:=Finset.range N) (fun j _ => by
      have hh := integral_mono_ae (μ:=μ.restrict A) integrable_condExp.integrableOn (ha j).integrableOn
        (ae_restrict_of_ae (hbound j))
      rw [setIntegral_condExp hm ((integrable_const (1:ℝ)).indicator (hE j)) hAm] at hh
      exact hh)
    rw [integral_finset_sum _ (fun j _ => ((integrable_const (1:ℝ)).indicator (hE j)).integrableOn)] at hfirst
    have hlast := integral_mono_ae (μ:=μ.restrict A) ((integrable_finset_sum _ (fun j _ => ha j)).integrableOn)
      hB.integrableOn (Eventually.of_forall (hprefix N))
    rw [integral_finset_sum _ (fun j _ => (ha j).integrableOn)] at hlast
    exact hfirst.trans (hsecond.trans hlast)
  have hlim : ∀ ω, Tendsto (fun N => (U N).indicator (fun _ => (1:ℝ)) ω) atTop
      (𝓝 ((⋃ j, E j).indicator (fun _ => (1:ℝ)) ω)) := by
    intro ω
    by_cases hu : ω ∈ ⋃ j, E j
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hu
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (j+1)] with N hN
      have hn : ω ∈ U N := Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨by simp only [Finset.mem_range];omega,hj⟩⟩
      simp only [Set.indicator_of_mem hn,Set.indicator_of_mem hu]
    · have hall : ∀ N, ω ∉ U N := by
        intro N hn
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hn
        obtain ⟨_,hj⟩ := Set.mem_iUnion.mp hj
        exact hu (Set.mem_iUnion.mpr ⟨j,hj⟩)
      simpa only [Set.indicator_of_notMem hu] using
        (tendsto_const_nhds : Tendsto (fun _N : ℕ => (0:ℝ)) atTop (𝓝 0)).congr
          (fun N => (Set.indicator_of_notMem (hall N) (fun _ => (1:ℝ))).symm)
  have ht := tendsto_integral_of_dominated_convergence (μ:=μ.restrict A) (fun _ => (1:ℝ))
    (fun N => (((integrable_const (1:ℝ)).indicator (hUm N)).aestronglyMeasurable).restrict)
    (integrable_const (1:ℝ))
    (fun N => Eventually.of_forall (fun ω => by
      by_cases hω : ω ∈ U N <;> simp [hω])) (Eventually.of_forall hlim)
  exact le_of_tendsto ht (Eventually.of_forall hi)

end Paper002.Moment
