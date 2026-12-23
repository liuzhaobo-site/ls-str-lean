import Paper.SourceNonexitScoreProbability
import Paper.SourceEntryEnergyPatch
set_option autoImplicit false
set_option maxHeartbeats 12000000
open Matrix MeasureTheory ProbabilityTheory Polynomial
open GramCov.RLS GramCov.LocalEnergy GramCov.FrozenTracking Paper002.Moment
open scoped BigOperators MatrixOrder
namespace GramCov.Nonexit

theorem source_actual_nonexit_entry_score_probability (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (Smap : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : Mat m) (hbij : Function.Bijective (GramCov.FrozenDerivative.actualParameterMap p (q+1) m k Ac Bc Smap W))
    (hmin : ∀z : ℂ,‖z‖≤1→((Paper002.Moment.BurstWindow.impulseInputPolynomial p q truth).map Complex.ofRealHom).eval z≠0)
    (Y c0 c1 C1 s Cs δ : ℝ) (hY : 0≤Y) (hc1 : 0<c1) (hc01 : c0≤c1) (hC1 : 0≤C1)
    (hs : 2<s) (hCs : 0≤Cs) (hδ : 0<δ) :
    ∃Q : ℝ,0<Q ∧ ∀{Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (F : Filtration ℕ mΩ) (Entry : Set Ω) (_hE : MeasurableSet[F 0] Entry) (s₀ : Ω→Paper002.ClosedState p q) (_hs₀ : Measurable[F 0] s₀)
      (r w : ℕ→Ω→ℝ) (_hr : ∀j,Measurable[F 0] (r j)) (_hrb : ∀j ω,ω∈Entry→|r j ω|≤Y)
      (_hw : ∀j,Measurable[F (j+1)] (w j)) (_hI : ∀ω∈Entry,(s₀ ω).1.2.PosDef)
      (L H : Ω→ℝ) (_hLm : Measurable[F 0] L) (_hHm : Measurable[F 0] H)
      (_hL : ∀ω∈Entry,1≤L ω) (_hH : ∀ω∈Entry,L ω≤H ω) (G : Set Ω) (_hG : MeasurableSet G),
      let Γ:=sourceCoordinateMatrix p q m k Ac Bc Smap W
      let run:=fun n ω=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      let e:=fun n ω=>GramCov.FrozenTracking.coordinateVector (GramCov.FrozenTracking.canonicalError p q m k truth (run n ω).1.1 Ac Bc Smap W hbij)
      let M:=fun n ω=>Γᵀ*(run n ω).1.2*Γ
      let rr:=fun n ω=>Γᵀ*ᵥPaper002.closedPhi p q (GramCov.FrozenTracking.fixedStateRun p q truth truth (fun j=>r j ω) 0 n) (r n ω)
      let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
      let B:=fun n ω=>referenceEnvelope (Γᵀ*(s₀ ω).1.2*Γ) P (fun j=>rr j ω) (H ω) n
      let good:=fun n ω=>‖WithLp.toLp 2 (e n ω)‖<δ ∧ ∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(B n ω*ᵥx))≤x ⬝ᵥ(M n ω*ᵥx)
      (∀ω∈Entry,∀x,L ω*Paper002.coordinateSquare x≤x ⬝ᵥ((Γᵀ*(s₀ ω).1.2*Γ)*ᵥx))→
      (∀ω∈Entry,Paper002.energy (s₀ ω).1.2 ((s₀ ω).1.1-truth)/L ω≤δ^2/16)→
      (∀ω∈G,ω∈Entry→∀N : ℕ,(∀j<N,good j ω)→c1 • B N ω≤M N ω ∧ M N ω≤C1 • B N ω)→
      (∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,Paper002.positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal Cs)→
      MeasurableSet {ω|∃N : ℕ,¬good N ω} ∧
      (∀ᵐω∂μ,ω∈Entry→μ[((G∩Entry)∩{ω|∃N : ℕ,¬good N ω}).indicator (fun _=>(1:ℝ))|F 0] ω≤
        Q*C1^(s/2)*((L ω)^(1-s/2)+(1+Real.log (1+H ω/L ω))*(L ω)^(-(s/2))))  := by
  classical
  obtain ⟨Q,hQ,hscore⟩:=source_actual_nonexit_score_probability p q m k truth Ac Bc Smap W hbij hmin Y c0 c1 C1 s Cs δ hY hc1 hc01 hC1 hs hCs hδ
  refine ⟨Q,hQ,?_⟩
  intro Ω mΩ μ inst F Entry hE s₀ hs₀ r w hr hrb hw hI L H hLm hHm hL hH G hG
  dsimp only
  intro hprior hentry hcompare hmean hhigh
  obtain ⟨dummy,hspm,hrpm,hHpm,hLpm,hIp,hrpb,hLp,hHp,hpriorp,hentryp,heq⟩:=
    source_entry_energy_patch F p q m k truth Ac Bc Smap W hbij Y δ hY Entry hE s₀ r H L hs₀ hr hHm hLm hI hrb hL hH hprior hentry
  let sp:=Entry.piecewise s₀ (fun _=>dummy)
  let rp:=fun j=>Entry.piecewise (r j) (fun _=>0)
  let Hp:=Entry.piecewise H (fun _=>1)
  let Lp:=Entry.piecewise L (fun _=>1)
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc Smap W
  let E:=strongEmbedding m (k+1)
  let Good:=fun (state : Paper002.ClosedState p q) (ref noise : ℕ→ℝ) (HH : ℝ) (N : ℕ)=>
    let run:=Paper002.closedRun p q truth state ref noise
    let e:=coordinateVector (canonicalError p q m k truth (run N).1.1 Ac Bc Smap W hbij)
    let rr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth ref 0 n) (ref n)
    let B:=referenceEnvelope (Γᵀ*state.1.2*Γ) (E*Eᵀ) rr HH N
    ‖WithLp.toLp 2 e‖<δ ∧ ∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(B*ᵥx))≤x ⬝ᵥ((Γᵀ*(run N).1.2*Γ)*ᵥx)
  let Bad : Set Ω:={ω|∃N : ℕ,¬Good (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (H ω) N}
  let Badp : Set Ω:={ω|∃N : ℕ,¬Good (sp ω) (fun j=>rp j ω) (fun j=>w j ω) (Hp ω) N}
  have hBad:MeasurableSet Bad:=by
    simp only [Bad,Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro N
    exact (F.le N) _ (source_actual_local_good_measurable F p q m k truth Ac Bc Smap W hbij s₀ hs₀ r w hr hw H hHm δ c0 N).compl
  have hEE:MeasurableSet Entry:=(F.le 0) _ hE
  have hcP:=hscore μ F sp hspm rp w hrpm hrpb hw hIp Lp Hp hLpm hHpm hLp hHp (G∩Entry) (hG.inter hEE) hpriorp hentryp (by
    intro ω hω N hpast
    obtain ⟨hsame,hrefsame,hHsame,hLsame⟩:=heq ω hω.2
    change sp ω=s₀ ω at hsame
    change ∀j,rp j ω=r j ω at hrefsame
    change Hp ω=H ω at hHsame
    change Lp ω=L ω at hLsame
    have hpre : ∀j<N,Good (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) (H ω) j:=by
      intro j hj
      have hstep:=hpast j hj
      change Good (sp ω) (fun i=>rp i ω) (fun i=>w i ω) (Hp ω) j at hstep
      simpa only [hsame,hrefsame,hHsame] using hstep
    have hc:=hcompare ω hω.1 hω.2 N hpre
    simpa only [hsame,hrefsame,hHsame] using hc) hmean hhigh
  have hset : (G∩Entry)∩Bad=(G∩Entry)∩Badp:=by
    ext ω
    by_cases he:ω∈Entry
    · obtain ⟨hsame,hrefsame,hHsame,hLsame⟩:=heq ω he
      change sp ω=s₀ ω at hsame
      change ∀j,rp j ω=r j ω at hrefsame
      change Hp ω=H ω at hHsame
      simp only [Set.mem_inter_iff,Bad,Badp,Set.mem_setOf_eq,hsame,hrefsame,hHsame]
    · simp only [Set.mem_inter_iff,he,and_false,false_and]
  dsimp only at hcP
  change MeasurableSet Badp ∧ μ[((G∩Entry)∩Badp).indicator (fun _=>(1:ℝ))|F 0]≤ᵐ[μ]
    (fun ω=>Q*C1^(s/2)*((Lp ω)^(1-s/2)+(1+Real.log (1+Hp ω/Lp ω))*(Lp ω)^(-(s/2)))) at hcP
  refine ⟨hBad,?_⟩
  filter_upwards [hcP.2] with ω hh
  intro he
  obtain ⟨hsame,hrefsame,hHsame,hLsame⟩:=heq ω he
  change Hp ω=H ω at hHsame
  change Lp ω=L ω at hLsame
  rw [hset]
  simpa only [hHsame,hLsame] using hh

end GramCov.Nonexit
