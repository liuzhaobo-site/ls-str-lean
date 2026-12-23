import Paper.FirCoolingPostProbability
import Paper.InitialTimeCell
import Paper.FirParameterEvents
import Paper.FirCoolingMargin
import Paper.FirCoolingProbabilityAssembly
import Paper.FirCoolingEvents
import Paper.SourceFirNonexitLogic
import Paper.SourceFirRestartRadius
import Paper.SourceFirCoordinates
import Paper.InitialHorizonProbability
import Paper.SourceFirOriginalHorizon
import Paper.SourceCoolingProbability
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option pp.maxSteps 500
set_option Elab.async false
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open GramCov.GrowthState Paper002.Moment.FirStoppedScore
open scoped BigOperators ENNReal ProbabilityTheory Classical
namespace GramCov.FirCooling
universe u

theorem source_fir_cooling_then_nonexit {q : ℕ} (b : Vec (q+1))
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
      (L : Ω→ℝ) (hLm : Measurable[F 0] L) (E : Set Ω) (hE : MeasurableSet[F 0] E)
      (hLarge : ∀ω∈E,Lstar≤L ω)
      (hprior : ∀ω∈E,∀x : Vec (0+(q+1)),L ω*coordinateSquare x≤x ⬝ᵥ((s₀ ω).1.2*ᵥx)),
      let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
      let run:=fun n ω=>Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      let V:=fun n ω=>sourceEnergy 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      let T:=fun ω=>q+1+⌈CB*Real.log (Real.exp 1+‖WithLp.toLp 2 (physicalHistory 0 q (s₀ ω))‖^2)⌉₊
      let BadCool : Set Ω:={ω | (∃n : ℕ,n≤T ω ∧ δsmall≤‖WithLp.toLp 2 ((run n ω).1.1-truth)‖) ∨ δsmall^2*L ω/16<V (T ω) ω}
      let BadFuture : Set Ω:={ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (‖WithLp.toLp 2 ((run (T ω+n) ω).1.1-truth)‖)}
      Measurable[F 0] T ∧ MeasurableSet (BadCool∪BadFuture) ∧
      (∀ᵐω∂μ,ω∈E→μ[(BadCool∪BadFuture).indicator (fun _=>(1:ℝ))|F 0] ω≤
        32*(V 0 ω+κ*(T ω:ℝ))/(δsmall^2*L ω)+C*(L ω)^(-(s-2)/4)) ∧
      ∀ω∉BadCool∪BadFuture,(∀n : ℕ,‖WithLp.toLp 2 ((run n ω).1.1-truth)‖<δ) ∧
        V (T ω) ω≤δsmall^2*L ω/16 ∧
        (∀i : Fin q,|(run (T ω) ω).2.2 i|≤MY) ∧
        ‖WithLp.toLp 2 (physicalHistory 0 q (run (T ω) ω))‖≤(q:ℝ)*MY := by
  classical
  obtain ⟨δ,hδ,hδD,hAll⟩:=source_fir_restart_nonexit_radius.{u} b hB D
  obtain ⟨δc,CB,MY,hδc,hCB,hMY,hCooling⟩:=source_fir_cooling_original_horizon b hB Y hY
  obtain ⟨C,Lbase,hC,hLbase,hApply⟩:=hAll MY Y s Ks hMY hY hs hs3 hKs
  let δsmall:=min δc (δ/2)
  let Lstar:=max Lbase 1
  have hsmall : 0<δsmall:=lt_min hδc (by positivity)
  have hsmallc : δsmall≤δc:=min_le_left _ _
  have hsmalld : δsmall≤δ/2:=min_le_right _ _
  have hsmalllt : δsmall<δ:=hsmalld.trans_lt (by linarith)
  refine ⟨δsmall,δ,CB,MY,C,Lstar,hsmall,hδ,hδD,hsmalllt,hCB,hMY,hC,le_max_right _ _,?_⟩
  intro Ω mΩ μ inst F s₀ hsm hI r w hr hw hrb κ hκ hmean hvar hhigh L hLm E hE hLarge hprior
  dsimp only
  let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
  let run:=fun n ω=>Paper002.closedRun 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
  let V:=fun n ω=>sourceEnergy 0 q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
  let err:=fun n ω=>‖WithLp.toLp 2 ((run n ω).1.1-truth)‖
  let T:=fun ω=>q+1+⌈CB*Real.log (Real.exp 1+‖WithLp.toLp 2 (physicalHistory 0 q (s₀ ω))‖^2)⌉₊
  let Gk:=fun k=>{ω | (∀n≤k,err n ω<δsmall) ∧ V k ω≤δsmall^2*L ω/16}
  let G : Set Ω:={ω | ω∈Gk (T ω)}
  let Badk:=fun k=>{ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (err (k+n) ω)}
  let BadFuture : Set Ω:={ω | ENNReal.ofReal δ≤⨆n : ℕ,ENNReal.ofReal (err (T ω+n) ω)}
  let BadCool : Set Ω:={ω | (∃n : ℕ,n≤T ω ∧ δsmall≤err n ω) ∨ δsmall^2*L ω/16<V (T ω) ω}
  have hT : Measurable[F 0] T:=@source_fir_cooling_original_horizon_measurable Ω (F 0) q CB s₀ hsm
  have hErr (n : ℕ) : Measurable[F n] (err n):=by
    have hrun:=GramCov.LocalEnergy.source_closed_run_adapted F 0 q truth s₀ hsm r w hr hw n
    exact @euclidean_norm_measurable Ω (F n) _ _ (hrun.fst.fst.sub measurable_const)
  have hVm (n : ℕ) : Measurable[F n] (V n):=source_energy_adapted F 0 q truth s₀ hsm r w hr hw n
  obtain ⟨hGk₀,_,_,_,hGC₀,_⟩:=
    cooling_events_measurable F err V L T δsmall δ hErr hVm hLm hT
  have hGk (k : ℕ) : MeasurableSet[F k] (Gk k):=hGk₀ k
  have hGC : Gᶜ=BadCool:=hGC₀
  have hLone (ω : Ω) (he : ω∈E) : 1≤L ω:=(le_max_right _ _).trans (hLarge ω he)
  have hCoolData (ω : Ω) (hgood : ω∈G) :
      (∀i : Fin q,|(run (T ω) ω).2.2 i|≤MY) ∧ ‖WithLp.toLp 2 (physicalHistory 0 q (run (T ω) ω))‖≤(q:ℝ)*MY:=by
    apply hCooling truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (fun j=>hrb j ω)
    intro j hj
    rw [←fir_physical_error_norm]
    exact ((hgood.1 j (Nat.le_of_lt hj)).le).trans hsmallc
  let α:=(s-2)/4
  let R:=fun ω=>C*(max 1 (L ω))^(-α)
  have hRn (ω : Ω) : 0≤R ω:=mul_nonneg hC (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  have hRm : Measurable[F 0] R:=measurable_const.mul ((measurable_const.max hLm).pow_const _)
  have hRbound (ω : Ω) : R ω≤C:=by
    have hh:=Real.rpow_le_rpow_of_nonpos zero_lt_one (le_max_left 1 (L ω)) (by dsimp only [α];linarith : -α≤0)
    simpa only [Real.one_rpow,mul_one] using mul_le_mul_of_nonneg_left hh hC
  have hRi : Integrable R μ:=Integrable.mono' (integrable_const C) (hRm.mono (F.le 0) le_rfl).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω=>by rw [Real.norm_of_nonneg (hRn ω)];exact hRbound ω))
  have hPost (k : ℕ) : ∀ᵐω∂μ,ω∈E→T ω=k→ω∈Gk k→μ[(Badk k).indicator (fun _=>(1:ℝ))|F k] ω≤R ω:=by
    exact cooling_post_probability b δsmall δ MY C Lbase s μ F run V L T E hLm hT hE hsmall.le hsmalld hLone
      (fun ω he=>(le_max_left _ _).trans (hLarge ω he))
      (fun j ω he=>fir_information_lower_of_physical q (run j ω) (L ω)
        (source_physical_information_lower 0 q truth (s₀ ω) (fun t=>r t ω) (fun t=>w t ω) (L ω) (hprior ω he) j))
      (fun j ω=>(fir_physical_error_energy q b (run j ω)).symm)
      (fun j Ek hEk hLmk hLg hPr hHi hEn=>hApply μ F s₀ hsm hI r w hr hw hrb hmean hhigh j Ek hEk L hLmk hLg hPr hHi hEn)
      hGk (fun ω hg=>(hCoolData ω hg).1) k
  have hFirst:=source_initial_horizon_exit_probability μ F 0 q truth s₀ hsm hI r w hr hw κ hκ hvar T hT δsmall hsmall L hLm E hE hLone hprior
  let A:=fun ω=>16*(V 0 ω+κ*(T ω:ℝ))/(δsmall^2*L ω)
  have hFirst' : ∀ᵐω∂μ,ω∈E→μ[BadCool.indicator (fun _=>(1:ℝ))|F 0] ω≤A ω:=by
    simpa only [BadCool,err,run,V,A] using hFirst
  have hAssembly:=cooling_probability_assembly μ F err V L T δsmall δ hErr hVm hLm hT E hE A R hRm hRi hRn hFirst' hPost
  have hMeas : MeasurableSet (BadCool∪BadFuture):=hAssembly.1
  have hProb : ∀ᵐω∂μ,ω∈E→μ[(BadCool∪BadFuture).indicator (fun _=>(1:ℝ))|F 0] ω≤A ω+(A ω+R ω):=hAssembly.2
  refine ⟨hT,hMeas,?_,?_⟩
  · filter_upwards [hProb] with ω hp
    intro he
    have hh:=hp he
    have hr : R ω=C*(L ω)^(-(s-2)/4):=by
      dsimp only [R,α];rw [max_eq_right (hLone ω he)];simp only [neg_div]
    rw [hr] at hh
    exact hh.trans_eq (two_cooling_budgets (V 0 ω+κ*(T ω:ℝ)) (δsmall^2*L ω) (C*(L ω)^(-(s-2)/4)))
  · intro ω hω
    have hc : ω∉BadCool:=fun hh=>hω (Or.inl hh)
    have hf : ω∉BadFuture:=fun hh=>hω (Or.inr hh)
    have hg : ω∈G:=by rw [←hGC] at hc;exact not_not.mp hc
    refine ⟨?_,hg.2,hCoolData ω hg⟩
    exact prefix_future_nonexit (fun n=>err n ω) (T ω) δsmall δ hsmalllt hg.1 hf
end GramCov.FirCooling
