import Paper.BurstKnownConditionalCoupling
set_option autoImplicit false
set_option maxHeartbeats 4000000
open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory ENNReal Topology
namespace Paper002.Moment.BurstWindow
-- main.tex340-365. Finite initial indices do not affect restoration of the original future process.
theorem coupled_known_success_of_eventually {Ω Ξ : Type*}
    [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : Filtration ℕ mΩ) (H : Filtration ℕ mΞ) (N : ℕ→ℕ) (hN : Tendsto N atTop atTop)
    (D : Set Ω) (hD : MeasurableSet[⨆n,F n] D)
    (Entry Target : ℕ→Set Ω)
    (hEntry : ∀n,MeasurableSet[F (N n)] (Entry n)) (hTarget : ∀n,MeasurableSet[mΩ] (Target n))
    (hsuccess : ∀ᶠn in atTop,∃E : Set (Ω×Ξ),MeasurableSet[mΩ.prod mΞ] E ∧
      (∀ᵐz∂μ.prod ν,z.1∈Entry n→(7/8:ℝ)≤(μ.prod ν)[E.indicator (fun _=>(1:ℝ))|(F (N n)).prod (H (N n))] z) ∧
      ∀z : Ω×Ξ,z.1∈D→z.1∈Entry n→z∈E→z.1∈Target n) :
    ∀ᵐω∂μ,ω∈D→∀ᶠn in atTop,ω∈Entry n→(3/4:ℝ)≤μ[(Target n).indicator (fun _=>(1:ℝ))|F (N n)] ω := by
  classical
  obtain ⟨n₀,hn₀⟩:=eventually_atTop.mp hsuccess
  choose E hE hEP hcouple using hn₀
  let Entry' : ℕ→Set Ω:=fun n=>if h : n₀≤n then Entry n else ∅
  let E' : ℕ→Set (Ω×Ξ):=fun n=>if h : n₀≤n then E n h else Set.univ
  have hEntry' (n : ℕ) : MeasurableSet[F (N n)] (Entry' n):=by
    dsimp [Entry']
    split_ifs <;> simp_all only [hEntry,MeasurableSet.empty]
  have hE' (n : ℕ) : MeasurableSet[mΩ.prod mΞ] (E' n):=by
    dsimp [E']
    split_ifs with h
    · exact hE n h
    · exact MeasurableSet.univ
  have hEP' (n : ℕ) : ∀ᵐz∂μ.prod ν,z.1∈Entry' n→(7/8:ℝ)≤
      (μ.prod ν)[(E' n).indicator (fun _=>(1:ℝ))|(F (N n)).prod (H (N n))] z:=by
    by_cases h : n₀≤n
    · simpa only [Entry',E',dif_pos h] using hEP n h
    · simp only [Entry',dif_neg h,Set.mem_empty_iff_false,IsEmpty.forall_iff,implies_true,Filter.Eventually.of_forall]
  have hcouple' (n : ℕ) (z : Ω×Ξ) (hd : z.1∈D) (he : z.1∈Entry' n) (hz : z∈E' n) : z.1∈Target n:=by
    by_cases h : n₀≤n
    · exact hcouple n h z hd (by simpa only [Entry',dif_pos h] using he) (by simpa only [E',dif_pos h] using hz)
    · simpa only [Entry',dif_neg h,Set.mem_empty_iff_false] using he
  have hh:=coupled_known_success_eventual μ ν F H N hN D hD Entry' Target E' hEntry' hTarget hE' hEP' hcouple'
  filter_upwards [hh] with ω hω hd
  filter_upwards [hω hd,eventually_ge_atTop n₀] with n hn hn₀ he
  exact hn (by simpa only [Entry',dif_pos hn₀] using he)
end Paper002.Moment.BurstWindow
