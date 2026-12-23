import LegacyPaper002.FirGuoApplication
import Paper.SourceInitialPatch
set_option autoImplicit false
set_option maxHeartbeats 9000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open Paper002.Moment.FirStoppedScore
open scoped BigOperators ENNReal ProbabilityTheory Classical
namespace GramCov.FirCooling
universe u

theorem source_fir_nonexit_initial_event_radius {q : ℕ} (b : Vec (q+1))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0) (D : FirFilterData b hB) :
    ∃δ : ℝ,0<δ ∧ δ≤D.radius ∧ ∀M Y s Ks : ℝ,0≤M→0≤Y→2<s→s<3→0≤Ks→
      ∃C Lstar : ℝ,0≤C ∧ 0<Lstar ∧ ∀L : ℝ,Lstar≤L→
      ∀{Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
      (E : Set Ω) (hE : MeasurableSet[F 0] E) (s₀ : Ω→Paper002.ClosedState 0 q) (hs : Measurable[F 0] s₀)
      (r w : ℕ→Ω→ℝ),
      (∀j,Measurable[F 0] (r j))→(∀j,Measurable[F (j+1)] (w j))→(∀j ω,|r j ω|≤Y)→
      (∀ω∈E,(s₀ ω).1.2.PosDef)→
      (∀ω∈E,∀x : Vec (q+1),L*coordinateSquare x≤x ⬝ᵥ(firActualInformation q (s₀ ω)*ᵥx))→
      (∀ω∈E,∀i : Fin q,|(s₀ ω).2.2 i|≤M)→
      (∀ω∈E,(firActualParameter q (s₀ ω)-b) ⬝ᵥ
        (firActualInformation q (s₀ ω)*ᵥ(firActualParameter q (s₀ ω)-b))≤L*δ^2/16)→
      (∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal Ks)→
      let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
      let run:=fun n ω=>Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      ∀ᵐω∂μ,ω∈E→μ[({v | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal
        (‖WithLp.toLp 2 (firActualParameter q (run n v)-b)‖)}).indicator (fun _=>(1:ℝ))|F 0] ω≤C*L^(-(s-2)/4) := by
  classical
  obtain ⟨δ,hδ,hδD,hAll⟩:=fir_nonexit_probability_with_radius.{u} b hB D
  refine ⟨δ,hδ,hδD,?_⟩
  intro M Y s Ks hM hY hs hs3 hKs
  obtain ⟨C,Lstar,hC,hLstar,hApply⟩:=hAll M Y s Ks hM hY hs hs3 hKs
  refine ⟨C,Lstar,hC,hLstar,?_⟩
  intro L hLarge Ω mΩ μ inst F E hE s₀ hsm r w hr hw hrb hI hprior hhist henergy hmean hhigh
  dsimp only
  let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
  let dummy : Paper002.ClosedState 0 q:=((truth,L • (1:Mat (0+(q+1)))),(0,0))
  let sp:=E.piecewise s₀ (fun _=>dummy)
  have hL : 0<L:=hLstar.trans_le hLarge
  have hsp : Measurable[F 0] sp:=hsm.piecewise hE measurable_const
  have hdI : dummy.1.2.PosDef:=Matrix.PosDef.one.smul hL
  have hdp : firActualParameter q dummy=b:=by ext i;simp only [dummy,firActualParameter,truth,Fin.append_right]
  have hdM : firActualInformation q dummy=L • (1:Mat (q+1)):=by
    ext i j
    simp [firActualInformation,dummy,Matrix.one_apply]
  have hspI (ω : Ω) : (sp ω).1.2.PosDef:=by
    by_cases he : ω∈E
    · simpa only [sp,Set.piecewise_eq_of_mem E _ _ he] using hI ω he
    · simpa only [sp,Set.piecewise_eq_of_notMem E _ _ he] using hdI
  have hsprior (ω : Ω) (x : Vec (q+1)) : L*coordinateSquare x≤x ⬝ᵥ(firActualInformation q (sp ω)*ᵥx):=by
    by_cases he : ω∈E
    · simpa only [sp,Set.piecewise_eq_of_mem E _ _ he] using hprior ω he x
    · rw [show sp ω=dummy from Set.piecewise_eq_of_notMem E _ _ he,hdM]
      simp only [Matrix.smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
      simp only [coordinateSquare,dotProduct,pow_two]
      rfl
  have hshist (ω : Ω) (i : Fin q) : |(sp ω).2.2 i|≤M:=by
    by_cases he : ω∈E
    · simpa only [sp,Set.piecewise_eq_of_mem E _ _ he] using hhist ω he i
    · simpa only [sp,Set.piecewise_eq_of_notMem E _ _ he,dummy,Pi.zero_apply,abs_zero] using hM
  have hsenergy (ω : Ω) : (firActualParameter q (sp ω)-b) ⬝ᵥ
      (firActualInformation q (sp ω)*ᵥ(firActualParameter q (sp ω)-b))≤L*δ^2/16:=by
    by_cases he : ω∈E
    · simpa only [sp,Set.piecewise_eq_of_mem E _ _ he] using henergy ω he
    · rw [show sp ω=dummy from Set.piecewise_eq_of_notMem E _ _ he,hdp,sub_self,zero_dotProduct]
      positivity
  have hp:=hApply L hLarge Ω μ F sp hsp r w hr hw hrb hspI hsprior hshist hsenergy hmean hhigh
  let Bad:=fun (s : Ω→Paper002.ClosedState 0 q)=>{v | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal
      (‖WithLp.toLp 2 (firActualParameter q (Paper002.closedRun 0 q truth (s v) (fun j=>r j v) (fun j=>w j v) n)-b)‖)}
  have hBad (st : Ω→Paper002.ClosedState 0 q) (hst : Measurable[F 0] st) : MeasurableSet (Bad st):=by
    apply measurableSet_le measurable_const
    apply Measurable.iSup
    intro n
    have hrun:=(GramCov.LocalEnergy.source_closed_run_adapted F 0 q truth st hst r w hr hw n).mono (F.le n) le_rfl
    have hparam : Measurable (fun ω=>firActualParameter q (Paper002.closedRun 0 q truth (st ω) (fun j=>r j ω) (fun j=>w j ω) n)):=by
      apply measurable_pi_lambda
      intro i
      exact (measurable_pi_apply (Fin.natAdd 0 i)).comp hrun.fst.fst
    exact (euclidean_norm_measurable _ (hparam.sub measurable_const)).ennreal_ofReal
  have iBad : Integrable ((Bad s₀).indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator (hBad s₀ hsm)
  have iPatched : Integrable ((Bad sp).indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator (hBad sp hsp)
  have hId : E.indicator ((Bad s₀).indicator (fun _=>(1:ℝ)))=E.indicator ((Bad sp).indicator (fun _=>(1:ℝ))):=by
    funext ω
    by_cases he : ω∈E
    · simp only [Set.indicator_of_mem he]
      have hh : sp ω=s₀ ω:=Set.piecewise_eq_of_mem E _ _ he
      simp only [Bad,Set.indicator_apply,Set.mem_setOf_eq,hh]
    · simp only [Set.indicator_of_notMem he]
  have hce:=condExp_congr_ae (μ:=μ) (m:=F 0) (Filter.Eventually.of_forall (congrFun hId))
  filter_upwards [hp,hce,condExp_indicator iBad hE,condExp_indicator iPatched hE] with ω hp hc hi hpI
  intro he
  rw [hi,hpI,Set.indicator_of_mem he,Set.indicator_of_mem he] at hc
  change μ[(Bad s₀).indicator (fun _=>(1:ℝ))|F 0] ω≤_
  rw [hc]
  exact hp
end GramCov.FirCooling
