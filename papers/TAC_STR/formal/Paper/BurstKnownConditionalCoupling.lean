import Paper.BurstConditionalCoupling
import Paper.SourceConditionalFallback
import Paper.GlobalAssembly
set_option autoImplicit false
set_option maxHeartbeats 4000000
open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory ENNReal Topology
namespace Paper002.Moment.BurstWindow

-- main.tex340-365. Only actual initial data are known; the original future moment stratum is allowed to be F_infinity measurable.
theorem coupled_conditional_success_on_known {Ω Ξ : Type*}
    [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : Filtration ℕ mΩ) (H : Filtration ℕ mΞ) (N : ℕ)
    (D Entry Target : Set Ω) (E : Set (Ω×Ξ))
    (hD : MeasurableSet[mΩ] D) (hEntry : MeasurableSet[F N] Entry) (hTarget : MeasurableSet[mΩ] Target)
    (hE : MeasurableSet[mΩ.prod mΞ] E) (η : ℝ) (hη : 0≤η)
    (hEP : ∀ᵐz∂μ.prod ν,z.1∈Entry → 1-η≤(μ.prod ν)[E.indicator (fun _=>(1:ℝ))|(F N).prod (H N)] z)
    (hcouple : ∀z : Ω×Ξ,z.1∈D → z.1∈Entry → z∈E → z.1∈Target) :
    ∀ᵐω∂μ,ω∈Entry →
      1-η-(μ[Dᶜ.indicator (fun _=>(1:ℝ))|F N]) ω≤μ[Target.indicator (fun _=>(1:ℝ))|F N] ω := by
  classical
  let EntryP : Set (Ω×Ξ):=Prod.fst ⁻¹' Entry
  have hEntryP : MeasurableSet[(F N).prod (H N)] EntryP:=by
    have hf : @Measurable (Ω×Ξ) Ω ((F N).prod (H N)) (F N) Prod.fst:=measurable_fst
    exact hf hEntry
  have hprod : (F N).prod (H N)≤mΩ.prod mΞ:=product_sigma_mono _ _ _ _ (F.le N) (H.le N)
  obtain ⟨hFallback,hFallbackP⟩:=GramCov.GlobalActual.conditional_fallback_probability ((F N).prod (H N))
    (μ.prod ν) hprod EntryP E hEntryP hE (1-η) (by linarith) hEP
  let TargetP : Set Ω:=Target∪Entryᶜ
  have hEntryA : MeasurableSet[mΩ] Entry:=(F.le N) _ hEntry
  have hTargetP : MeasurableSet[mΩ] TargetP:=hTarget.union hEntryA.compl
  have hcouple' : ∀z : Ω×Ξ,z.1∈D → z∈(EntryP∩E)∪EntryPᶜ → z.1∈TargetP:=by
    intro z hd hz
    by_cases he : z.1∈Entry
    · rcases hz with hz|hz
      · exact Or.inl (hcouple z hd he hz.2)
      · exact (hz he).elim
    · exact Or.inr he
  have hb:=coupled_conditional_success_lower μ ν F H N D TargetP ((EntryP∩E)∪EntryPᶜ) hD hTargetP hFallback η
    hFallbackP hcouple'
  have hpoint : Entry.indicator (TargetP.indicator (fun _=>(1:ℝ)))=
      Entry.indicator (Target.indicator (fun _=>(1:ℝ))):=by
    funext ω
    by_cases he : ω∈Entry <;> by_cases ht : ω∈Target <;> simp [TargetP,he,ht]
  have hCEp:=condExp_indicator (μ:=μ) ((integrable_const (1:ℝ)).indicator hTargetP) hEntry
  rw [hpoint] at hCEp
  have hCE:=condExp_indicator (μ:=μ) ((integrable_const (1:ℝ)).indicator hTarget) hEntry
  filter_upwards [hb,hCEp,hCE] with ω hb hp ht
  intro he
  simp only [Set.indicator_of_mem he] at hp ht
  rw [←hp,ht] at hb
  exact hb

-- Restoring the true process loses an asymptotically vanishing conditional localization probability, not an unproved uniform noise bound.
theorem coupled_known_success_eventual {Ω Ξ : Type*}
    [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : Filtration ℕ mΩ) (H : Filtration ℕ mΞ) (N : ℕ→ℕ) (hN : Tendsto N atTop atTop)
    (D : Set Ω) (hD : MeasurableSet[⨆n,F n] D)
    (Entry Target : ℕ→Set Ω) (E : ℕ→Set (Ω×Ξ))
    (hEntry : ∀n,MeasurableSet[F (N n)] (Entry n)) (hTarget : ∀n,MeasurableSet[mΩ] (Target n))
    (hE : ∀n,MeasurableSet[mΩ.prod mΞ] (E n))
    (hEP : ∀n,∀ᵐz∂μ.prod ν,z.1∈Entry n → (7/8:ℝ)≤(μ.prod ν)[(E n).indicator (fun _=>(1:ℝ))|(F (N n)).prod (H (N n))] z)
    (hcouple : ∀(n : ℕ)(z : Ω×Ξ),z.1∈D → z.1∈Entry n → z∈E n → z.1∈Target n) :
    ∀ᵐω∂μ,ω∈D → ∀ᶠn in atTop,ω∈Entry n → (3/4:ℝ)≤μ[(Target n).indicator (fun _=>(1:ℝ))|F (N n)] ω := by
  have hDa : MeasurableSet[mΩ] D:=(iSup_le fun n=>F.le n) _ hD
  have hp : ∀ᵐω∂μ,∀n,ω∈Entry n →
      (7/8:ℝ)-(μ[Dᶜ.indicator (fun _=>(1:ℝ))|F (N n)]) ω≤μ[(Target n).indicator (fun _=>(1:ℝ))|F (N n)] ω:=by
    apply ae_all_iff.mpr
    intro n
    simpa only [show (1:ℝ)-1/8=7/8 by norm_num] using
      coupled_conditional_success_on_known μ ν F H (N n) D (Entry n) (Target n) (E n) hDa (hEntry n) (hTarget n) (hE n)
        (1/8) (by norm_num)
        (by simpa only [show (1:ℝ)-1/8=7/8 by norm_num] using hEP n) (hcouple n)
  have hlevy:=GramCov.conditional_indicator_limit μ F Dᶜ hD.compl
  filter_upwards [hp,hlevy] with ω hp hlevy hd
  have hzero : Tendsto (fun n=>μ[Dᶜ.indicator (fun _=>(1:ℝ))|F (N n)] ω) atTop (𝓝 0):=by
    simpa only [Set.indicator_of_notMem (show ω∉Dᶜ from fun hh=>hh hd)] using hlevy.comp hN
  filter_upwards [hzero.eventually (eventually_lt_nhds (show (0:ℝ)<1/8 by norm_num))] with n hn he
  have hh:=hp n he
  linarith only [hh,hn]
end Paper002.Moment.BurstWindow
