import Paper.SourceCountableLocalization
import Paper.SourceActualBurstSelection
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory ENNReal Topology

-- main.tex366: the eventual rational/integer stratum is F_infinity measurable; it is not assumed known at finite n.
theorem known_positive_bounds_countable_localization {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (F : Filtration ℕ mΩ) (P : ℝ→ℝ→ℕ→Ω→Prop)
    (hP : ∀c C n,MeasurableSet[F n] {ω | P c C n ω})
    (hmono : ∀ω n c C d D,0<d→d≤c→C≤D→P c C n ω→P d D n ω)
    (hfinite : ∀ᵐω∂μ,∃c C : ℝ,0<c ∧ 0<C ∧ ∀ᶠn in atTop,P c C n ω) :
    let D : (ℕ×ℕ)→Set Ω:=fun i=>{ω | ∀n,i.2≤n→P (1/((i.1:ℝ)+1)) ((i.1:ℝ)+1) n ω}
    (∀i,MeasurableSet[⨆n,F n] (D i)) ∧ (∀ᵐω∂μ,∃i,ω∈D i) := by
  dsimp only
  constructor
  · intro i
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter (fun n=>MeasurableSet.iInter (fun _=>
      (le_iSup (fun n=>F n) n) _ (hP _ _ n)))
  · exact (positive_bounds_countable_localization μ P
      (fun c C n=>(F.le n) _ (hP c C n)) hmono hfinite).2

-- The known per-time test is a separate F_n event; no future stratum is used as an F_n premise.
theorem source_known_countable_burst_tests {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s_init : Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ)
    (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j)) (s ν γ : ℝ)
    (hs : 0≤s) (hsν : s≤ν)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,
      Paper002.positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
        (fun x=>ENNReal.ofReal (|w j x|^ν)) ω≤ENNReal.ofReal K)
    (P : ℝ→ℝ→ℕ→Ω→Prop)
    (hP : ∀c C n,MeasurableSet[Paper002.fullReferenceFiltration r w hr hw n] {ω | P c C n ω})
    (hmono : ∀ω n c C d D,0<d→d≤c→C≤D→P c C n ω→P d D n ω)
    (hfinite : ∀ᵐω∂μ,∃c C : ℝ,0<c ∧ 0<C ∧ ∀ᶠn in atTop,P c C n ω) :
    let F:=Paper002.fullReferenceFiltration r w hr hw
    let B : (ℕ×ℕ)→Set Ω:=fun i=>{ω | ∀n,i.2≤n→P (1/((i.1:ℝ)+1)) ((i.1:ℝ)+1) n ω}
    let D : ((ℕ×ℕ)×(ℕ×ℕ))→Set Ω:=fun i=>Paper002.jointLocalization μ F r w s i.1∩B i.2
    let A : ((ℕ×ℕ)×(ℕ×ℕ))→ℕ→Set Ω:=fun i n=>if i.2.2≤n then
      sourceBurstEligible p q truth s_init r w γ n∩{ω | P (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) n ω} else ∅
    (∀i,MeasurableSet[⨆n,F n] (D i)) ∧
      (∀i,∀ω∈D i,ω∈Paper002.momentLocalization μ F w s i.1.2) ∧
      (∀ᵐω∂μ,∃i,ω∈D i) ∧ (∀i n,MeasurableSet[F n] (A i n)) ∧
      (∀i,∀ω∈D i,∀ᶠn in atTop,ω∈sourceBurstEligible p q truth s_init r w γ n→ω∈A i n) := by
  dsimp only
  let F:=Paper002.fullReferenceFiltration r w hr hw
  let B : (ℕ×ℕ)→Set Ω:=fun i=>{ω | ∀n,i.2≤n→P (1/((i.1:ℝ)+1)) ((i.1:ℝ)+1) n ω}
  have hb:=known_positive_bounds_countable_localization μ F P hP hmono hfinite
  have haug:=source_augmented_localization μ r w hr hw s ν hs hsν href hhigh B hb.1 hb.2
  refine ⟨haug.1,haug.2.1,haug.2.2,?_ ,?_⟩
  · intro i n
    split_ifs
    · exact (source_burst_eligible_measurable p q truth s_init r w hr hw γ n).inter (hP _ _ n)
    · exact @MeasurableSet.empty Ω (F n)
  · intro i ω hω
    filter_upwards [eventually_ge_atTop i.2.2] with n hn hsel
    exact by simpa only [if_pos hn] using And.intro hsel (hω.2 n hn)

-- A future localization D is converted to genuinely known tests by its conditional indicator.
theorem conditional_localization_known_tests {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (D : Set Ω)
    (hD : MeasurableSet[⨆n,F n] D) (ε : ℝ) (hε : 0<ε) :
    let A:=fun n : ℕ=>{ω | 1-ε≤(μ[D.indicator (fun _=>(1:ℝ))|F n]) ω}
    (∀n,MeasurableSet[F n] (A n)) ∧ (∀ᵐω∂μ,ω∈D→∀ᶠn in atTop,ω∈A n) := by
  dsimp only
  constructor
  · intro n
    letI : MeasurableSpace Ω:=F n
    exact measurableSet_le measurable_const stronglyMeasurable_condExp.measurable
  · filter_upwards [Paper002.conditional_indicator_limit μ F D hD] with ω hω hmem
    have hlim : Tendsto (fun n=>(μ[D.indicator (fun _=>(1:ℝ))|F n]) ω) atTop (nhds 1):=by
      simpa only [Set.indicator_of_mem hmem] using hω
    exact hlim.eventually (eventually_ge_nhds (show 1-ε<1 by linarith))

end GramCov.GlobalActual
