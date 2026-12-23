import Paper.SourceConfidenceStage
import Paper.SourcePrefixKeptNoise
import Paper.SourcePrefixLocalization
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter Set Paper002
open scoped ProbabilityTheory ENNReal Topology

-- main.tex350–366: each rational/integer cell may require its own strictly positive terminal cross tolerance.
-- The tolerance is selected after the cell constants, before selecting the eventual start time.
theorem source_tolerant_confidence_first_stage {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    (P : ℝ→ℝ→ℝ→ℕ→Ω→Prop)
    (hP : ∀c C ε n,MeasurableSet[Paper002.fullReferenceFiltration r w hr hw (N1 n)] {ω | P c C ε n ω})
    (hmono : ∀ω n ε c C d D,0<d→d≤c→C≤D→P c C ε n ω→P d D ε n ω)
    (hfinite : ∀ᵐω∂μ,∃c C : ℝ,0<c ∧ 0<C ∧ ∀ε : ℝ,0<ε→∀ᶠn in atTop,
      ω∈sourceBurstEligible p q truth s_init r w γ n→ω∈G n→P c C ε n ω)
    (hprobG : ∀n,(fun _=>(3/4:ℝ))≤ᵐ[μ]
      μ[(G n).indicator (fun _=>(1:ℝ))|Paper002.fullReferenceFiltration r w hr hw n])
    (tol : (ℕ×ℕ)→ℕ→ℝ) (htol : ∀i j,0<tol i j) :
    let F:=Paper002.fullReferenceFiltration r w hr hw
    let B : ((ℕ×ℕ)×(ℕ×ℕ))→Set Ω:=fun i=>{ω | ∀n,i.2.2≤n→
      ω∈sourceBurstEligible p q truth s_init r w γ n→ω∈G n→
        P (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) (tol i.1 i.2.1) n ω}
    let D:=fun i=>Paper002.jointLocalization μ F r w s i.1∩B i
    let A:=fun i n=>if i.2.2≤n then
      sourceBurstEligible p q truth s_init r w γ n∩
        ({ω | ∀j,|r j ω|≤(i.1.1:ℝ)}∩{ω | (23/24:ℝ)≤(μ[(D i).indicator (fun _=>(1:ℝ))|F n]) ω}) else ∅
    let GG:=fun i n=>G n∩(sourceBurstEligible p q truth s_init r w γ n∩
      ({ω | P (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) (tol i.1 i.2.1) n ω}∩
      (sourceMomentPrefixKeep μ F w s i.1.2 (N1 n)∩{ω | ∀j,|r j ω|≤(i.1.1:ℝ)})))
    (∀i,MeasurableSet[⨆n,F n] (D i)) ∧
      (∀i,∀ω∈D i,ω∈Paper002.jointLocalization μ F r w s i.1) ∧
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
  let B:=fun (i : (ℕ×ℕ)×(ℕ×ℕ))=>{ω | ∀n,i.2.2≤n→ω∈Eligible n→ω∈G n→
    P (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) (tol i.1 i.2.1) n ω}
  have hBm (i : (ℕ×ℕ)×(ℕ×ℕ)) : MeasurableSet[⨆n,F n] (B i):=by
    simp only [B,Set.setOf_forall]
    apply MeasurableSet.iInter
    intro n
    apply MeasurableSet.iInter
    intro _
    have heq : {ω | ω∈Eligible n→ω∈G n→P (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) (tol i.1 i.2.1) n ω}=
        (Eligible n)ᶜ∪(G n)ᶜ∪{ω | P (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) (tol i.1 i.2.1) n ω}:=by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_compl_iff,imp_iff_not_or,or_assoc]
    rw [heq]
    exact (((le_iSup (fun n=>F n) n) _ (hEligible n)).compl.union
      ((le_iSup (fun n=>F n) (N1 n)) _ (hG n)).compl).union
      ((le_iSup (fun n=>F n) (N1 n)) _ (hP _ _ _ n))
  let D:=fun i : (ℕ×ℕ)×(ℕ×ℕ)=>Paper002.jointLocalization μ F r w s i.1∩B i
  have hDm (i : (ℕ×ℕ)×(ℕ×ℕ)) : MeasurableSet[⨆n,F n] (D i):=
    (Paper002.joint_localization_measurable μ r w hr hw s i.1).inter (hBm i)
  have hcover : ∀ᵐω∂μ,∃i,ω∈D i:=by
    filter_upwards [Paper002.joint_localization_cover μ r w hr hw s ν hs hsν href hhigh,hfinite] with ω hl hf
    obtain ⟨ab,hab⟩:=hl
    obtain ⟨c,C,hc,hC,hf⟩:=hf
    obtain ⟨j,hj⟩:=exists_nat_one_div_lt hc
    obtain ⟨l,hl⟩:=exists_nat_ge C
    let t:=max j l
    have htj : (j:ℝ)+1≤(t:ℝ)+1:=by exact_mod_cast Nat.add_le_add_right (Nat.le_max_left j l) 1
    have htc : 1/((t:ℝ)+1)≤c:=
      (one_div_le_one_div_of_le (by positivity : 0<(j:ℝ)+1) htj).trans hj.le
    have hCt : C≤(t:ℝ)+1:=by
      have hh : (l:ℝ)≤t:=by exact_mod_cast Nat.le_max_right j l
      linarith only [hl,hh]
    obtain ⟨N,hN⟩:=eventually_atTop.mp (hf (tol ab t) (htol ab t))
    refine ⟨(ab,(t,N)),hab,?_⟩
    intro n hn he hg
    exact hmono ω n (tol ab t) c C _ _ (by positivity) htc hCt (hN n hn he hg)
  let A:=fun (i : (ℕ×ℕ)×(ℕ×ℕ)) n=>if i.2.2≤n then Eligible n∩
    ({ω | ∀j,|r j ω|≤(i.1.1:ℝ)}∩{ω | (23/24:ℝ)≤(μ[(D i).indicator (fun _=>(1:ℝ))|F n]) ω}) else ∅
  let T:=fun (i : (ℕ×ℕ)×(ℕ×ℕ)) n=>Eligible n∩({ω | P (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) (tol i.1 i.2.1) n ω}∩
    (sourceMomentPrefixKeep μ F w s i.1.2 (N1 n)∩{ω | ∀j,|r j ω|≤(i.1.1:ℝ)}))
  have hTm (i : (ℕ×ℕ)×(ℕ×ℕ)) (n : ℕ) : MeasurableSet[F (N1 n)] (T i n):=
    ((F.mono (hN1 n)) _ (hEligible n)).inter ((hP _ _ _ n).inter ((source_moment_prefix_keep_measurable μ F w s i.1.2 (N1 n)).inter
      (source_reference_cell_adapted r w hr hw i.1.1 (N1 n))))
  refine ⟨hDm,(fun _ _ h=>h.1),hcover,?_,?_,?_,?_⟩
  · intro i n
    change MeasurableSet[F n] (A i n)
    dsimp only [A]
    split_ifs
    · have hRef:=source_reference_cell_adapted r w hr hw i.1.1 n
      letI : MeasurableSpace Ω:=F n
      exact (hEligible n).inter (hRef.inter
        (measurableSet_le measurable_const stronglyMeasurable_condExp.measurable))
    · exact @MeasurableSet.empty Ω (F n)
  · intro i n
    simpa only [T,Set.inter_assoc] using (hG n).inter (hTm i n)
  · intro i n
    by_cases hn : i.2.2≤n
    · have hsub : D i∩Eligible n∩G n⊆T i n:=by
        rintro ω ⟨⟨hd,he⟩,hg⟩
        refine ⟨he,hd.2 n hn he hg,?_,hd.1.1⟩
        exact source_localization_subset_prefix_keep μ F w s i.1.2 (N1 n) hd.1.2
      have hh:=localized_good_event_conditional_lower (F n) μ (F.le n) (D i) (Eligible n) (G n) (T i n)
        ((iSup_le (fun n=>F.le n)) _ (hDm i)) (hEligible n) ((F.le _) _ (hG n)) ((F.le _) _ (hTm i n))
        (3/4) (1/24) hsub (hprobG n)
      filter_upwards [hh] with ω hh hω
      have he : ω∈Eligible n ∧ (∀j,|r j ω|≤(i.1.1:ℝ)) ∧ (23/24:ℝ)≤(μ[(D i).indicator (fun _=>(1:ℝ))|F n]) ω:=by
        simpa only [A,if_pos hn,Set.mem_inter_iff,Set.mem_setOf_eq] using hω
      have hb:=hh he.1 (by linarith only [he.2.2])
      norm_num only [show (3/4:ℝ)-1/24=17/24 by norm_num] at hb
      simpa only [T,Set.inter_assoc] using hb
    · exact ae_of_all μ (fun ω hω=>by
        have hf : False:=by simpa only [A,if_neg hn,Set.mem_empty_iff_false] using hω
        exact hf.elim)
  · intro i
    have hh:=conditional_localization_known_tests μ F (D i) (hDm i) (1/24) (by norm_num)
    filter_upwards [hh.2] with ω hh hd
    filter_upwards [hh hd,eventually_ge_atTop i.2.2] with n hconf hn he
    change ω∈A i n
    simp only [A,if_pos hn,Set.mem_inter_iff,Set.mem_setOf_eq]
    exact ⟨he,hd.1.1,by linarith only [hconf]⟩
end GramCov.GlobalActual
