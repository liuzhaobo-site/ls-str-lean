import Paper.SourceFirGlobalCooling
import Paper.SourceFirPerformanceData
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Asymptotics Set Paper002 Paper002.Moment
open GramCov.GrowthState Paper002.Moment.FirStoppedScore
open scoped ProbabilityTheory ENNReal Topology BigOperators Classical
namespace GramCov.FirCooling
universe u

theorem source_fir_cooling_original_performance (guo : GuoRegularizedFixedPrior.{u}) {q : ℕ} (b : Vec (q+1))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0)
    (D : FirFilterData b hB) (Y s Ks : ℝ) (hY : 0≤Y) (hs : 2<s) (hs3 : s<3) (hKs : 0≤Ks) :
    ∃δsmall δ CB MY C Lstar : ℝ,0<δsmall ∧ 0<δ ∧ δ≤D.radius ∧ δsmall<δ ∧ 0<CB ∧ 0≤MY ∧ 0≤C ∧ 1≤Lstar ∧
      ∀{Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
      (s₀ : Ω→Paper002.ClosedState 0 q) (hsm : Measurable[F 0] s₀) (hI : ∀ω,(s₀ ω).1.2.PosDef)
      (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
      (hrb : ∀j ω,|r j ω|≤Y) (κ : ℝ) (hκ : 0<κ)
      (hmean : ∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)
      (hvar : ∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)
      (hhigh : ∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal Ks)
      (N : ℕ) (L : Ω→ℝ) (hLm : Measurable[F N] L) (E : Set Ω) (hE : MeasurableSet[F N] E)
      (hLarge : ∀ω∈E,Lstar≤L ω)
      (hprior : ∀ω∈E,∀x : Vec (0+(q+1)),L ω*coordinateSquare x≤x ⬝ᵥ
        ((Paper002.closedRun 0 q (Fin.append (fun i : Fin 0=>Fin.elim0 i) b) (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).1.2*ᵥx)),
      let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
      let run:=fun n ω=>Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      let V:=fun n ω=>sourceEnergy 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      let T:=fun ω=>q+1+⌈CB*Real.log (Real.exp 1+‖WithLp.toLp 2 (physicalHistory 0 q (run N ω))‖^2)⌉₊
      let BadCool : Set Ω:={ω | (∃n : ℕ,n≤T ω ∧ δsmall≤‖WithLp.toLp 2 ((run (N+n) ω).1.1-truth)‖) ∨ δsmall^2*L ω/16<V (N+T ω) ω}
      let BadFuture : Set Ω:={ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (‖WithLp.toLp 2 ((run (N+(T ω+n)) ω).1.1-truth)‖)}
      let Fail : Set Ω:={ω | ¬(Paper002.regressorEnergy
          (Paper002.closedTrajectory 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))
            =O[Filter.atTop] (fun n=>(n:ℝ)) ∧
        (fun n=>∑j∈Finset.range n,(Paper002.closedResidual 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) j)^2)
          =o[Filter.atTop] (fun n=>(n:ℝ)))}
      Measurable[F N] T ∧ MeasurableSet (BadCool∪BadFuture) ∧
      (∀ᵐω∂μ,ω∈E→μ[(BadCool∪BadFuture).indicator (fun _=>(1:ℝ))|F N] ω≤
        32*(V N ω+κ*(T ω:ℝ))/(δsmall^2*L ω)+C*(L ω)^(-(s-2)/4)) ∧
      (∀ω∉BadCool∪BadFuture,(∀n : ℕ,‖WithLp.toLp 2 ((run (N+n) ω).1.1-truth)‖<δ) ∧
        V (N+T ω) ω≤δsmall^2*L ω/16 ∧
        (∀i : Fin q,|(run (N+T ω) ω).2.2 i|≤MY) ∧
        ‖WithLp.toLp 2 (physicalHistory 0 q (run (N+T ω) ω))‖≤(q:ℝ)*MY) ∧
      (∀ᵐω∂μ,ω∉BadCool∪BadFuture→ω∉Fail) ∧ MeasurableSet Fail ∧
      ∀ᵐω∂μ,ω∈E→μ[Fail.indicator (fun _=>(1:ℝ))|F N] ω≤
        32*(V N ω+κ*(T ω:ℝ))/(δsmall^2*L ω)+C*(L ω)^(-(s-2)/4) := by
  obtain ⟨δsmall,δ,CB,MY,C,Lstar,hsml,hδ,hδD,hsd,hCB,hMY,hC,hLstar,hApply⟩:=
    source_fir_global_cooling_and_accepted_rates.{u} guo b hB D Y s Ks hY hs hs3 hKs
  refine ⟨δsmall,δ,CB,MY,C,Lstar,hsml,hδ,hδD,hsd,hCB,hMY,hC,hLstar,?_⟩
  intro Ω mΩ μ inst F s₀ hsm hI r w hr hw hrb κ hκ hmean hvar hhigh N L hLm E hE hLarge hprior
  dsimp only
  let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
  let run:=fun n ω=>Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
  let V:=fun n ω=>sourceEnergy 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
  let T:=fun ω=>q+1+⌈CB*Real.log (Real.exp 1+‖WithLp.toLp 2 (physicalHistory 0 q (run N ω))‖^2)⌉₊
  let BadCool : Set Ω:={ω | (∃n : ℕ,n≤T ω ∧ δsmall≤‖WithLp.toLp 2 ((run (N+n) ω).1.1-truth)‖) ∨ δsmall^2*L ω/16<V (N+T ω) ω}
  let BadFuture : Set Ω:={ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (‖WithLp.toLp 2 ((run (N+(T ω+n)) ω).1.1-truth)‖)}
  let Fail : Set Ω:={ω | ¬(Paper002.regressorEnergy
      (Paper002.closedTrajectory 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))
        =O[atTop] (fun n=>(n:ℝ)) ∧
    (fun n=>∑j∈Finset.range n,(Paper002.closedResidual 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) j)^2)
      =o[atTop] (fun n=>(n:ℝ)))}
  have hApp:=hApply μ F s₀ hsm hI r w hr hw hrb κ hκ hmean hvar hhigh N L hLm E hE hLarge hprior
  dsimp only at hApp
  have hFail : MeasurableSet Fail:=source_actual_performance_measurable F 0 q truth s₀ hsm r w hr hw
  have hGood : ∀ᵐω∂μ,ω∉BadCool∪BadFuture→ω∉Fail:=by
    filter_upwards [hApp.2.2.2.2] with ω hp hg
    have hrates:=hp hg
    exact fun hf=>hf (source_global_rates_from_log_tail 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N hrates.1 hrates.2.2)
  have hMono:=conditional_failure_of_ae_good μ (F N) (BadCool∪BadFuture) Fail hApp.2.1 hFail hGood
  refine ⟨hApp.1,hApp.2.1,hApp.2.2.1,hApp.2.2.2.1,hGood,hFail,?_⟩
  filter_upwards [hMono,hApp.2.2.1] with ω hm hp
  intro he
  exact hm.trans (hp he)
end GramCov.FirCooling
