import Paper.LocalizedFailureBudget
import Paper.SmallestEigenvalueMeasurable
import Paper.SourceFirOriginalPerformance
import Paper.SourceContinuedNoiseData
import Paper.SourceBoundedReference
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option Elab.async false
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Asymptotics Set Paper002 Paper002.Moment
open GramCov.GrowthState Paper002.Moment.FirStoppedScore GramCov.GlobalActual
open scoped ProbabilityTheory ENNReal Topology BigOperators Classical
namespace GramCov.FirCooling
universe u

theorem source_fir_localized_failure_budget (guo : GuoRegularizedFixedPrior.{u}) {q : ℕ} (b : Vec (q+1))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0)
    (D : FirFilterData b hB) (a bcap : ℕ) (s σ : ℝ) (hs : 2<s) (hs3 : s<3) (hσ : 0<σ^2) :
    ∃δ CB C Lstar : ℝ,0<δ ∧ 0<CB ∧ 0≤C ∧ 1≤Lstar ∧
      ∀{Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
      (s_init : ClosedState 0 q) (hI : s_init.1.2.PosDef)
      (hmean : ∀j,μ[w j|fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
      (hvar : ∀j,positiveConditionalMoment (fullReferenceFiltration r w hr hw j) μ
        (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2)) (N : ℕ),
      let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
      let run:=fun n ω=>Paper002.closedRun 0 q truth s_init (fun j=>r j ω) (fun j=>w j ω) n
      let L:=fun ω=>Paper002.Moment.BurstWindow.smallestEigenvalue (show 0<0+(q+1) by omega)
        (run N ω).1.2 (Paper002.closed_information_positive 0 q truth s_init hI (fun j=>r j ω) (fun j=>w j ω) N).isHermitian
      let V:=fun ω=>energy (run N ω).1.2 ((run N ω).1.1-truth)
      let T:=fun ω=>q+1+⌈CB*Real.log (Real.exp 1+‖WithLp.toLp 2 (physicalHistory 0 q (run N ω))‖^2)⌉₊
      ∀ᵐω∂μ,Lstar≤L ω→
        μ[(closedFailure 0 q truth s_init r w∩jointLocalization μ (fullReferenceFiltration r w hr hw) r w s (a,bcap)).indicator
          (fun _=>(1:ℝ))|fullReferenceFiltration r w hr hw N] ω≤
          32*(V ω+σ^2*(T ω:ℝ))/(δ^2*L ω)+C*(L ω)^(-(s-2)/4) := by
  let K:=max (bcap:ℝ) (|σ|^s)
  have hK : 0≤K:=(Nat.cast_nonneg (α:=ℝ) bcap).trans (le_max_left _ _)
  obtain ⟨δ,δbig,CB,MY,C,Lstar,hδ,hδbig,hδD,hδlt,hCB,hMY,hC,hLstar,hApply⟩:=
    source_fir_cooling_original_performance.{u} guo b hB D (a:ℝ) s K (Nat.cast_nonneg a) hs hs3 hK
  refine ⟨δ,CB,C,Lstar,hδ,hCB,hC,hLstar,?_⟩
  intro Ω mΩ μ inst r w hr hw s_init hI hmean hvar N
  dsimp only
  let F:=fullReferenceFiltration r w hr hw
  let H:=productFiltration F signFiltration
  let Hf:=GramCov.shiftedFiltration H N
  let ρ:=μ.prod (signPathMeasure σ)
  letI : IsProbabilityMeasure (signPathMeasure σ):=sign_path_probability σ
  let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
  let run:=fun n ω=>Paper002.closedRun 0 q truth s_init (fun j=>r j ω) (fun j=>w j ω) n
  have hrun (n : ℕ) : Measurable[F n] (run n):=Paper002.closed_run_adapted 0 q truth s_init r w hr hw n
  have hIP (ω : Ω) : (run N ω).1.2.PosDef:=Paper002.closed_information_positive 0 q truth s_init hI (fun j=>r j ω) (fun j=>w j ω) N
  let L:=fun ω=>Paper002.Moment.BurstWindow.smallestEigenvalue (show 0<0+(q+1) by omega) (run N ω).1.2 (hIP ω).isHermitian
  have hLm : Measurable[F N] L:=@smallest_eigenvalue_measurable Ω (F N) _ (by omega) _ (hrun N).fst.snd (fun ω=>(hIP ω).isHermitian)
  let Entry : Set Ω:={ω|Lstar≤L ω}
  have hEntry : MeasurableSet[F N] Entry:=measurableSet_le measurable_const hLm
  let sn:=fun z : Ω×(ℕ→ℝ)=>run N z.1
  let rr:=fun j (z : Ω×(ℕ→ℝ))=>boundedReference (a:ℝ) (r (N+j)) z.1
  let ww:=fun j=>continuedNoise μ F w s N (ENNReal.ofReal (bcap:ℝ)) (N+j)
  have hdata:=source_continued_noise_data_from_original_variance μ F w
    (fun j=>full_reference_innovation_measurable r w hr hw j) σ s hσ hmean hvar N bcap
  have hsn : Measurable[Hf 0] sn:=by
    simpa only [Hf,GramCov.shiftedFiltration,Nat.add_zero,H,sn,productFiltration] using (hrun N).comp measurable_fst
  have hrr (j : ℕ) : Measurable[Hf 0] (rr j):=by
    have hrj:=@bounded_reference_measurable Ω (F N) (a:ℝ) (r (N+j)) (full_reference_measurable r w hr hw (N+j) N)
    simpa only [Hf,GramCov.shiftedFiltration,Nat.add_zero,H,rr,productFiltration] using hrj.comp measurable_fst
  have hww (j : ℕ) : Measurable[Hf (j+1)] (ww j):=by
    simpa only [Hf,GramCov.shiftedFiltration,ww,Nat.add_assoc] using hdata.1 (N+j)
  have hmm (j : ℕ) : ρ[ww j|Hf j]=ᵐ[ρ]fun _=>0:=by
    simpa only [ρ,Hf,GramCov.shiftedFiltration,ww] using hdata.2.1 (N+j)
  have hvv (j : ℕ) : ρ[(fun z=>ww j z^2)|Hf j]=ᵐ[ρ]fun _=>σ^2:=by
    simpa only [ρ,Hf,GramCov.shiftedFiltration,ww] using hdata.2.2.1 (N+j)
  have hhh (j : ℕ) : positiveConditionalMoment (Hf j) ρ (fun z=>ENNReal.ofReal (|ww j z|^s))≤ᵐ[ρ]fun _=>ENNReal.ofReal K:=by
    simpa only [ρ,Hf,GramCov.shiftedFiltration,ww,K] using hdata.2.2.2.1 (N+j) (Nat.le_add_right N j)
  have hLp : Measurable[Hf 0] (fun z : Ω×(ℕ→ℝ)=>L z.1):=by
    simpa only [Hf,GramCov.shiftedFiltration,Nat.add_zero,H,productFiltration] using hLm.comp measurable_fst
  have hEp : MeasurableSet[Hf 0] (Prod.fst ⁻¹' Entry):=by
    simpa only [Hf,GramCov.shiftedFiltration,Nat.add_zero,H,productFiltration] using hEntry.preimage measurable_fst
  have hApp:=hApply ρ Hf sn hsn (fun z=>hIP z.1) rr ww hrr hww
    (fun j z=>bounded_reference_bound (a:ℝ) (Nat.cast_nonneg a) (r (N+j)) z.1)
    (σ^2) hσ hmm hvv hhh 0 (fun z=>L z.1) (by simpa using hLp) (Prod.fst ⁻¹' Entry)
    (by simpa using hEp) (fun z hz=>hz)
    (by
      intro z hz x
      simpa only [show ∀(st : Paper002.ClosedState 0 q) (rf wf : ℕ→ℝ),Paper002.closedRun 0 q truth st rf wf 0=st from fun _ _ _=>rfl,sn] using smallest_eigenvalue_quadratic_bound (by omega) (run N z.1).1.2 (hIP z.1).isHermitian x)
  dsimp only at hApp
  let Fail : Set (Ω×(ℕ→ℝ)):={z|¬(regressorEnergy (Paper002.closedTrajectory 0 q truth (sn z) (fun j=>rr j z) (fun j=>ww j z))=O[atTop](fun n=>(n:ℝ)) ∧
      (fun n=>∑j∈Finset.range n,(Paper002.closedResidual 0 q truth (sn z) (fun j=>rr j z) (fun j=>ww j z) j)^2)=o[atTop](fun n=>(n:ℝ)))}
  let E:=closedFailure 0 q truth s_init r w∩jointLocalization μ F r w s (a,bcap)
  have hE : MeasurableSet E:=(iSup_le F.le) _ ((closed_failure_measurable 0 q truth s_init r w hr hw).inter
    (joint_localization_measurable μ r w hr hw s (a,bcap)))
  have htransfer : ∀ᵐz∂ρ,z.1∈E→z∈Fail:=by
    apply ae_of_all
    intro z hz hgood
    have hweq:=hdata.2.2.2.2 z.1 hz.2.2 z.2
    have hreq : (fun j=>rr j z)=(fun j=>r (N+j) z.1):=funext fun j=>bounded_reference_agrees (a:ℝ) (r (N+j)) z.1 (hz.2.1 (N+j))
    have hweq' : (fun j=>ww j z)=(fun j=>w (N+j) z.1):=funext fun j=>congrFun hweq (N+j)
    rw [hreq,hweq'] at hgood
    exact hz.1 (source_actual_rates_from_restart 0 q truth s_init (fun j=>r j z.1) (fun j=>w j z.1) N hgood.2 hgood.1)
  have hp:=conditional_coupled_failure_budget (F N) (signFiltration N) μ (signPathMeasure σ)
    (F.le N) (signFiltration.le N) E Fail Entry
    (fun ω=>32*(energy (run N ω).1.2 ((run N ω).1.1-truth)+σ^2*((q+1+⌈CB*Real.log (Real.exp 1+‖WithLp.toLp 2 (physicalHistory 0 q (run N ω))‖^2)⌉₊:ℕ):ℝ))/(δ^2*L ω)+C*(L ω)^(-(s-2)/4))
    hE (by simpa only [Fail,truth] using hApp.2.2.2.2.2.1) htransfer (by
      simpa only [Hf,GramCov.shiftedFiltration,H,productFiltration,Nat.add_zero,Nat.zero_add,show ∀(st : Paper002.ClosedState 0 q) (rf wf : ℕ→ℝ),Paper002.closedRun 0 q truth st rf wf 0=st from fun _ _ _=>rfl,
        sourceEnergy,run,sn,truth,Fail,ρ,Set.mem_preimage] using hApp.2.2.2.2.2.2)
  simpa only [E,Entry,F,L,run,truth] using hp
end GramCov.FirCooling
