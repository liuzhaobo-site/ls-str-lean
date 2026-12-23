import Paper.SourceLocalizedGoodProbability
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory ENNReal Topology

-- main.tex350–366: random future bounds are localized in F_infinity, and only their conditional confidence is tested at n.
-- The first actual good stage is G_n intersected with F_(N1 n) data tests, never with the future stratum D_i itself.
theorem source_actual_confidence_localization {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s_init : Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ)
    (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j)) (s ν γ : ℝ)
    (hs : 0≤s) (hsν : s≤ν)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,
      Paper002.positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
        (fun x=>ENNReal.ofReal (|w j x|^ν)) ω≤ENNReal.ofReal K)
    (N1 : ℕ→ℕ) (hN1 : ∀n,n≤N1 n) (G : ℕ→Set Ω)
    (hG : ∀n,MeasurableSet[Paper002.fullReferenceFiltration r w hr hw (N1 n)] (G n))
    (P : ℝ→ℝ→ℕ→Ω→Prop)
    (hP : ∀c C n,MeasurableSet[Paper002.fullReferenceFiltration r w hr hw (N1 n)] {ω | P c C n ω})
    (hmono : ∀ω n c C d D,0<d→d≤c→C≤D→P c C n ω→P d D n ω)
    (hfinite : ∀ᵐω∂μ,∃c C : ℝ,0<c ∧ 0<C ∧ ∀ᶠn in atTop,
      ω∈sourceBurstEligible p q truth s_init r w γ n→ω∈G n→P c C n ω)
    (hprobG : ∀n,(fun _=>(3/4:ℝ))≤ᵐ[μ]
      μ[(G n).indicator (fun _=>(1:ℝ))|Paper002.fullReferenceFiltration r w hr hw n]) :
    let F:=Paper002.fullReferenceFiltration r w hr hw
    let B : (ℕ×ℕ)→Set Ω:=fun i=>{ω | ∀n,i.2≤n→
      ω∈sourceBurstEligible p q truth s_init r w γ n→ω∈G n→P (1/((i.1:ℝ)+1)) ((i.1:ℝ)+1) n ω}
    let D : ((ℕ×ℕ)×(ℕ×ℕ))→Set Ω:=fun i=>Paper002.jointLocalization μ F r w s i.1∩B i.2
    let A : ((ℕ×ℕ)×(ℕ×ℕ))→ℕ→Set Ω:=fun i n=>if i.2.2≤n then
      sourceBurstEligible p q truth s_init r w γ n∩
        {ω | (23/24:ℝ)≤(μ[(D i).indicator (fun _=>(1:ℝ))|F n]) ω} else ∅
    let GG : ((ℕ×ℕ)×(ℕ×ℕ))→ℕ→Set Ω:=fun i n=>G n∩{ω | P (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) n ω}
    (∀i,MeasurableSet[⨆n,F n] (D i)) ∧
      (∀i,∀ω∈D i,ω∈Paper002.momentLocalization μ F w s i.1.2) ∧
      (∀ᵐω∂μ,∃i,ω∈D i) ∧
      (∀i n,MeasurableSet[F n] (A i n)) ∧ (∀i n,MeasurableSet[F (N1 n)] (GG i n)) ∧
      (∀i n,∀ᵐω∂μ,ω∈A i n→(17/24:ℝ)≤(μ[(GG i n).indicator (fun _=>(1:ℝ))|F n]) ω) ∧
      (∀i,∀ᵐω∂μ,ω∈D i→∀ᶠn in atTop,
        ω∈sourceBurstEligible p q truth s_init r w γ n→ω∈A i n) := by
  classical
  dsimp only
  let F:=Paper002.fullReferenceFiltration r w hr hw
  let Eligible:=fun n=>sourceBurstEligible p q truth s_init r w γ n
  have hEligible (n : ℕ) : MeasurableSet[F n] (Eligible n):=
    source_burst_eligible_measurable p q truth s_init r w hr hw γ n
  let PP:=fun c C n ω=>ω∈Eligible n→ω∈G n→P c C n ω
  have hPP (c C : ℝ) (n : ℕ) : MeasurableSet[F (N1 n)] {ω | PP c C n ω}:=by
    have he : {ω | PP c C n ω}=(Eligible n)ᶜ∪(G n)ᶜ∪{ω | P c C n ω}:=by
      ext ω
      simp only [PP,Set.mem_setOf_eq,Set.mem_union,Set.mem_compl_iff,imp_iff_not_or,or_assoc]
    rw [he]
    exact (((F.mono (hN1 n)) _ (hEligible n)).compl.union (hG n).compl).union (hP c C n)
  let B : (ℕ×ℕ)→Set Ω:=fun i=>{ω | ∀n,i.2≤n→PP (1/((i.1:ℝ)+1)) ((i.1:ℝ)+1) n ω}
  have hBm (i : ℕ×ℕ) : MeasurableSet[⨆n,F n] (B i):=by
    simp only [B,Set.setOf_forall]
    exact MeasurableSet.iInter (fun n=>MeasurableSet.iInter (fun _=>
      (le_iSup (fun n=>F n) (N1 n)) _ (hPP _ _ n)))
  have hBCover : ∀ᵐω∂μ,∃i,ω∈B i:=
    (positive_bounds_countable_localization μ PP (fun c C n=>(F.le _) _ (hPP c C n))
      (fun ω n c C d D hd hdc hCD hold he hg=>hmono ω n c C d D hd hdc hCD (hold he hg)) hfinite).2
  let D:=fun i : (ℕ×ℕ)×(ℕ×ℕ)=>Paper002.jointLocalization μ F r w s i.1∩B i.2
  have haug:=source_augmented_localization μ r w hr hw s ν hs hsν href hhigh B hBm hBCover
  have hDm (i : (ℕ×ℕ)×(ℕ×ℕ)) : MeasurableSet[⨆n,F n] (D i):=haug.1 i
  let A:=fun (i : (ℕ×ℕ)×(ℕ×ℕ)) n=>if i.2.2≤n then Eligible n∩
    {ω | (23/24:ℝ)≤(μ[(D i).indicator (fun _=>(1:ℝ))|F n]) ω} else ∅
  let GG:=fun (i : (ℕ×ℕ)×(ℕ×ℕ)) n=>G n∩{ω | P (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) n ω}
  refine ⟨haug.1,haug.2.1,haug.2.2,?_ ,?_ ,?_ ,?_⟩
  · intro i n
    change MeasurableSet[F n] (A i n)
    dsimp only [A]
    split_ifs
    · letI : MeasurableSpace Ω:=F n
      exact (hEligible n).inter (measurableSet_le measurable_const stronglyMeasurable_condExp.measurable)
    · exact @MeasurableSet.empty Ω (F n)
  · intro i n
    exact (hG n).inter (hP _ _ n)
  · intro i n
    by_cases hn : i.2.2≤n
    · have hsub : D i∩Eligible n∩G n⊆{ω | P (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) n ω}:=by
        rintro ω ⟨⟨hd,he⟩,hg⟩
        exact hd.2 n hn he hg
      have hh:=localized_good_event_conditional_lower (F n) μ (F.le n) (D i) (Eligible n) (G n)
        {ω | P (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) n ω}
        ((iSup_le (fun n=>F.le n)) _ (hDm i)) (hEligible n) ((F.le _) _ (hG n)) ((F.le _) _ (hP _ _ n))
        (3/4) (1/24) hsub (hprobG n)
      filter_upwards [hh] with ω hh hω
      have hω' : ω∈Eligible n ∧ (23/24:ℝ)≤(μ[(D i).indicator (fun _=>(1:ℝ))|F n]) ω:=by
        simpa only [A,if_pos hn,Set.mem_inter_iff,Set.mem_setOf_eq] using hω
      have hb:=hh hω'.1 (by linarith [hω'.2])
      norm_num at hb
      simpa only [one_div] using hb
    · exact ae_of_all μ (fun ω hω=>by
        have hf : False:=by simpa only [A,if_neg hn,Set.mem_empty_iff_false] using hω
        exact hf.elim)
  · intro i
    have hh:=conditional_localization_known_tests μ F (D i) (hDm i) (1/24) (by norm_num)
    filter_upwards [hh.2] with ω hh hd
    filter_upwards [hh hd,eventually_ge_atTop i.2.2] with n hconf hn he
    change ω∈A i n
    simp only [A,if_pos hn,Set.mem_inter_iff,Set.mem_setOf_eq]
    refine ⟨he,?_⟩
    linarith only [hconf]

end GramCov.GlobalActual
