import Paper.SourceB1B2JointBudget
import Paper.SourceB3ActualComparison
import Paper.SourceComparisonOnEntry
import Paper.SourceAuxiliaryOnEntry
import Paper.SourceIdealFullProbability
import Paper.SourceB3Absorption
import Paper.SourceB3Conditional
import Paper.SourceAnnihilatorCompatibility
set_option autoImplicit false
set_option maxHeartbeats 24000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
  GramCov.AuxiliaryScore MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal ProbabilityTheory Classical Topology
open Paper002.Moment.BurstWindow

/-- Actual local B.3 probability assembly. The original A.5 entry supplies the inverse separately; every other probability estimate is obtained here from the raw source model. -/
theorem source_actual_b3_entry_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q a k : ℕ) (hp : 1≤p) (truth : Vec (p+(q+1)))
    (D Ac Bc : ℝ[X]) (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : (a+1)+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin (a+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) (a+1) Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W) (Y : ℝ) (hY : 0≤Y)
    (κ s K γ Kinv η0 : ℝ) (hκ : 0<κ) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K)
    (hγ : γ<1) (hγs : 1<γ*s/2) (hKinv : 0≤Kinv) (hη0 : 0<η0) :
    let hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
    let ES:=strongEmbedding (a+1) (k+1)
    ∃Kprior U l c1 C1 : ℝ,∃Rslow : ℝ→ℝ,
      1≤Kprior ∧ 0≤U ∧ 0<l ∧ 0<c1 ∧ 0<C1 ∧ Measurable Rslow ∧
      (∀x,0≤Rslow x) ∧ Tendsto Rslow atTop atTop ∧ Tendsto (fun x=>Rslow x/x) atTop (nhds 0) ∧
      ∀c0 : ℝ,0<c0→∃δ : ℝ,0<δ ∧
      ∀(ℱ : Filtration ℕ mΩ),
      (∀i : Fin (p+(q+1)-1),NormalizedMatrixLowerBound μ (residueFiltration ℱ ((2*(p+(q+1)))-(p+(q+1)-1)+i.val) (p+(q+1)-1)) ((a+1)+(k+1)+1))→
      ∀(E : Set Ω)(s₀ : Ω→Paper002.ClosedState p q)(r w : ℕ→Ω→ℝ)(H L : Ω→ℝ),
      MeasurableSet[ℱ 0] E→(∀ω∈E,(s₀ ω).1.2.PosDef)→Measurable[ℱ 0] s₀→
      (∀j,Measurable[ℱ 0] (r j))→(∀j ω,|r j ω|≤Y)→
      (∀j,Measurable[ℱ (j+1)] (w j))→(∀j,μ[w j|ℱ j]=ᵐ[μ]fun _=>0)→
      (∀j,μ[(fun ω=>(w j ω)^2)|ℱ j]=ᵐ[μ]fun _=>κ)→
      (∀j,positiveConditionalMoment (ℱ j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
      Measurable[ℱ 0] H→Measurable[ℱ 0] L→(∀ω∈E,Kprior≤L ω)→(∀ω∈E,L ω≤H ω)→
      let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let ee:=fun j ω=>canonicalError p q (a+1) k truth (run j ω).1.1 Ac Bc S W hbij
      let e:=fun j ω=>coordinateVector (ee j ω)
      let M0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
      let M:=fun j ω=>Γᵀ*(run j ω).1.2*Γ
      let V:=fun j ω=>e j ω ⬝ᵥ(M j ω*ᵥe j ω)
      let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
      let BB:=fun j ω=>referenceEnvelope (M0 ω) (ES*ESᵀ) (fun i=>rr i ω) (H ω) j
      let Rraw:=fun j ω=>ESᵀ*(GramCov.initialReferenceEnvelope (M0 ω) (ES*ESᵀ) (fun i=>rr i ω) j)⁻¹
      let D0:=fun ω=>1+V 0 ω+‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2+Rslow (L ω)+Real.log (H ω/L ω)
      (∀ω∈E,∀x,L ω*coordinateSquare x≤x ⬝ᵥ(M0 ω*ᵥx))→
      (∀ω∈E,H ω=1+‖euclideanOperator (M0 ω)‖)→
      (∀j ω,ω∈E→‖euclideanOperator (Rraw j ω)‖≤Kinv/(L ω+j))→
      ∃Eβ : Ω→ℝ,Measurable Eβ ∧ (∀ω,0≤Eβ ω) ∧
      ∀ε η : ℝ,0<ε→0<η→∃Lstar ζ : ℝ,Kprior≤Lstar ∧ 0<ζ ∧
      let Entry : Set Ω:={ω|ω∈E ∧ Lstar≤L ω ∧ D0 ω/L ω≤ζ}
      ∃Gbudget : Set Ω,MeasurableSet Gbudget ∧
      (∀ᵐω∂μ,ω∈Entry→1-η≤μ[Gbudget.indicator (fun _=>(1:ℝ))|ℱ 0] ω) ∧
      (∀ᵐω∂μ,ω∈Gbudget→ω∈Entry→Eβ ω≤ε*L ω) ∧
      ∃G : Set Ω,MeasurableSet G ∧ MeasurableSet[ℱ 0] Entry ∧
      (∀ᵐω∂μ,ω∈Entry→1-(η0+η)≤μ[G.indicator (fun _=>(1:ℝ))|ℱ 0] ω) ∧
      ∀ᵐω∂μ,ω∈G→ω∈Entry→Eβ ω≤ε*L ω ∧ ∀N : ℕ,
        (∀j<N,‖WithLp.toLp 2 (e j ω)‖≤δ)→(∀j<N,Paper002.closedGain p q (run j ω)≠0)→
        (∀j<N,∀x,c0*(x ⬝ᵥ(BB j ω*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))→
        (l*Real.log (1+(N:ℝ)/H ω)-Eβ ω≤∑j∈Finset.range N,‖WithLp.toLp 2 (ESᵀ*ᵥe j ω)‖^2 ∧
        (∑j∈Finset.range N,‖WithLp.toLp 2 (ESᵀ*ᵥe j ω)‖^2)≤U*Real.log (1+(N:ℝ)/H ω)+Eβ ω) ∧
        ∀x,c1*(x ⬝ᵥ(BB N ω*ᵥx))≤x ⬝ᵥ(M N ω*ᵥx) ∧ x ⬝ᵥ(M N ω*ᵥx)≤C1*(x ⬝ᵥ(BB N ω*ᵥx)) := by
  dsimp only
  let hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
  let ES:=strongEmbedding (a+1) (k+1)
  let F:=sourceNoiseMatrix (a+1) Bc W
  let c:=sourceNoiseImpulse (a+1) Bc W
  have hBfn : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0:=by
    intro z hz
    simpa only [←hmodelB,input_polynomial_ofFn] using hmin z hz
  have hb : truth (Fin.natAdd p 0)≠0:=by
    have hz:=hBfn 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero,trueInputCoefficients] using hz
  have hminaeval : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z (D*Bc)≠0:=by
    intro z hz
    simpa only [Polynomial.aeval_def,Polynomial.eval_map] using hmin z hz
  have hBcmin : ∀z : ℂ,‖z‖≤1→(Bc.map Complex.ofRealHom).eval z≠0:=by
    intro z hz
    exact (mul_ne_zero_iff.mp (by simpa only [Polynomial.map_mul,Polynomial.eval_mul] using hmin z hz)).2
  have hdegree : Bc.natDegree<a+1:=by omega
  have hstable : ∀i,Summable (fun j=>|((F^j)*ᵥc) i|):=source_canonical_noise_summable a Bc hdegree hBcmin W hW
  obtain ⟨Kprior,C,Cd,cjoint,δcomp,Rslow,hKprior,hC,hCd,hcj,hδcomp,hRsm,hRsn,hRst,hRsratio,hB1⟩:=
    source_local_energy_annihilator_joint_budget μ p q (a+1) k hp truth D Ac Bc hmodelA hmodelB hcop hAc hBc hA hB htight hsize
      hTrueA hTrueB hmin S hS W hW Y hY κ s K γ hκ hs hs4 hK hγ hγs
  obtain ⟨Cphi,Cxi,Cz,hCphi,hCxi,hCz,hIdeal⟩:=source_actual_ideal_full_probability μ p q (a+1) k truth
    (by simpa only [hmodelB] using hmin) Ac Bc S W F c hstable Y κ s K (η0/4) hY hκ hs hs4 hK (by positivity)
  obtain ⟨cAux,Raux,hcAux,hRaux,hAux⟩:=source_actual_auxiliary_log_on_entry μ p q a k truth Ac Bc hdegree hBcmin hBfn
    S W hW hbij s κ K Y (η0/4) hs hs4 hκ hK hY (by positivity)
  obtain ⟨δsrc,δinfo,Creg,Cf,cg,U,l,Ci,Cref,Q,cs,cw,CE,c1,C1,hδsrc,hδinfo,hδle,hCreg,hCf,hcg,hU,hl,hCi,hCref,hQ,hcs,hcw,hCE,hc1,hC1,hPath⟩:=
    source_actual_b3_comparison_from_loss p q (a+1) k truth D Ac Bc hD hDdeg hmodelA hmodelB hb hminaeval hAc hA hB hTrueA hTrueB hsize S hS W hW hbij
      Kinv Cphi Cxi Cz (2*C) (Cd*(1+2*C)) cAux cjoint Y hKinv hCphi hCz (by positivity) (by positivity) hcAux hcj hY
  refine ⟨Kprior,U,l,c1,C1,Rslow,hKprior,hU,hl,hc1,hC1,hRsm,hRsn,hRst,hRsratio,?_⟩
  intro c0 hc0
  obtain ⟨δB,σ,hδB,hσ,hσ1,hAccuracy⟩:=hB1 c0 hc0
  let δ:=min δB δsrc
  have hδ : 0<δ:=lt_min hδB hδsrc
  refine ⟨δ,hδ,?_⟩
  intro ℱ hTropp E s₀ r w H L hE hI hsm hr hrY hw hmean hvar hhigh hHm hLm hLK hHL
  let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let ee:=fun j ω=>canonicalError p q (a+1) k truth (run j ω).1.1 Ac Bc S W hbij
  let e:=fun j ω=>coordinateVector (ee j ω)
  let M0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
  let M:=fun j ω=>Γᵀ*(run j ω).1.2*Γ
  let V:=fun j ω=>e j ω ⬝ᵥ(M j ω*ᵥe j ω)
  let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
  let BB:=fun j ω=>referenceEnvelope (M0 ω) (ES*ESᵀ) (fun i=>rr i ω) (H ω) j
  let Rraw:=fun j ω=>ESᵀ*(GramCov.initialReferenceEnvelope (M0 ω) (ES*ESᵀ) (fun i=>rr i ω) j)⁻¹
  let Mstar:=fun ω=>‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2
  let D0:=fun ω=>1+V 0 ω+Mstar ω+Rslow (L ω)+Real.log (H ω/L ω)
  intro hprior hclock hRentry
  have hL1 (ω : Ω) (he : ω∈E) : 1≤L ω:=hKprior.trans (hLK ω he)
  have hLp (ω : Ω) (he : ω∈E) : 0<L ω:=zero_lt_one.trans_le (hL1 ω he)
  have hVeq (j : ℕ) (ω : Ω) : V j ω=Paper002.energy (run j ω).1.2 ((run j ω).1.1-truth):=by
    simpa only [Paper002.energy,star_trivial] using source_coordinate_energy_identity p q (a+1) k truth (run j ω).1.1 Ac Bc S W hbij (run j ω).1.2
  have hVn (ω : Ω) (he : ω∈E) : 0≤V 0 ω:=by
    rw [hVeq]
    simpa only [Paper002.energy,star_trivial,run,Paper002.closedRun] using (hI ω he).posSemidef.2 ((s₀ ω).1.1-truth)
  have hlog (ω : Ω) (he : ω∈E) : 0≤Real.log (H ω/L ω):=Real.log_nonneg ((one_le_div (hLp ω he)).mpr (hHL ω he))
  have hDn (ω : Ω) (he : ω∈E) : 0≤D0 ω:=by
    have hv0:=hVn ω he
    have hl0:=hlog ω he
    have hr0:=hRsn (L ω)
    dsimp only [D0,Mstar]
    positivity
  have hVD (ω : Ω) (he : ω∈E) : V 0 ω≤D0 ω:=by
    have hh:=hlog ω he
    have hm : 0≤Mstar ω:=sq_nonneg _
    dsimp only [D0]
    linarith only [hm,hRsn (L ω),hh]
  have hhist (ω : Ω) (he : ω∈E) : Mstar ω≤D0 ω:=by
    have hh:=hlog ω he
    dsimp only [D0]
    linarith only [hVn ω he,hRsn (L ω),hh]
  have hVm : Measurable[ℱ 0] (V 0):=@initial_coordinate_energy_measurable Ω (ℱ 0) p q (a+1) k truth Ac Bc S W hbij s₀ hsm
  have hMm : Measurable[ℱ 0] Mstar:=(@euclidean_norm_measurable Ω (ℱ 0) _ _ (@physical_history_measurable Ω (ℱ 0) p q s₀ hsm)).pow_const 2
  have hDm : Measurable[ℱ 0] D0:=(((measurable_const.add hVm).add hMm).add (hRsm.comp hLm)).add ((hHm.div hLm).log)
  let Base : Set Ω:={ω|ω∈E ∧ D0 ω≤L ω}
  have hBase : MeasurableSet[ℱ 0] Base:=hE.inter (measurableSet_le hDm hLm)
  obtain ⟨J,X,R,hRm,hRi,hReq,hJn,hXn,hRn,hRprob,hJfin,hXfin⟩:=source_actual_comparison_remainders_on_entry μ ℱ p q (a+1) k truth
    (by simpa only [hmodelB] using hmin) Ac Bc S W hbij F c hstable Y κ (Cd*(1+2*C)) (2*C) Kinv c0 δB hY hκ (by positivity) (by positivity) hKinv hc0
    Base hBase s₀ hsm (fun ω he=>hI ω he.1) r w hr hrY hw hmean (fun j=>by simpa only [pow_two] using hvar j)
    L H D0 hLm hHm hDm (fun ω he=>hL1 ω he.1) (fun ω he=>hHL ω he.1) (fun ω he=>hDn ω he.1) (fun ω he=>he.2)
    (fun ω he=>hprior ω he.1) (fun j ω he=>hRentry j ω he.1)
  obtain ⟨Ldummy,ζdummy,hLdummy,hζdummy,hFactory⟩:=hAccuracy 1 1 zero_lt_one zero_lt_one
  have hBudgetData:=hFactory ℱ hTropp E s₀ r w H L hE hI hsm hr hrY hw hmean hvar hhigh hHm hLm hLK hHL hprior
  let Tmap:=sourceAnnihilatorParameterMap p q (a+1) k Ac Bc S W
  let edge:=2*(p+(q+1))
  let shift:=edge-(p+(q+1)-1)
  let Prefix:=fun N ω=>(∀j<N,‖ee j ω‖≤δB) ∧ (∀j<N,Paper002.closedGain p q (run j ω)≠0) ∧
    (∀j<N,∀x : Vec ((a+1)+(k+1)),c0*(x ⬝ᵥ(BB j ω*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))
  let zeta:=fun t ω=>actualAnnihilatorRemainderPair p (q+1) ((a+1)+(k+1)) (1+D*Ac) (D*Bc) Tmap (fun j=>e j ω)
    (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
    (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (natInnovationSignal (fun i=>r i ω)) t
  let Bzeta:=prefixErrorBudget Prefix (fun t ω=>(zeta t ω).2^2+∑i,(zeta t ω).1 i^2) edge
  let Bmatrix:=matrixComparisonBudget ((a+1)+(k+1)+1) edge
    (sourceFrozenComparisonRow p (q+1) ((a+1)+(k+1)) (1+D*Ac) (D*Bc) Tmap (2*δcomp) cjoint
      (fun z ω=>natInnovationSignal (fun i=>r i ω) z) (fun j ω=>WithLp.toLp 2 (e j ω)) w)
  let EL:=fun ω=>Bmatrix ω/2+Bzeta ω
  have hELm : Measurable EL:=hBudgetData.1
  have hELn (ω : Ω) : 0≤EL ω:=hBudgetData.2.1 ω
  let den:=8*(1+Kinv^2*Cxi^2)
  let aa0:=Raux/den+(edge:ℝ)*δinfo^2
  let aav:=16/den
  let aad:=48*Cphi*Kinv^2*δsrc^2*(Creg*(1+2*C))/den+U
  let aar:=8/den
  let aae:=2/(cjoint*cg)
  let aaq:=96*(Kinv^2*(Creg*(1+2*C))*(2*C))/den
  let alpha:=cjoint/(2*Ci)
  let te:=1/Ci
  let tb:=alpha*CE
  let t0:=alpha*(CE*((shift:ℝ)*δinfo^2+U*shift+1)+(cs+cw)*edge)+alpha*(edge:ℝ)*Q^2
  let Eβ:=Base.piecewise (fun ω=>aa0+aav*V 0 ω+aad*D0 ω+aar*max 0 (R ω)+aae*EL ω+aaq*(D0 ω+1)^2/L ω) (fun _=>0)
  have hden : 0<den:=by dsimp only [den];positivity
  have ha0 : 0≤aa0:=by dsimp only [aa0];positivity
  have hav : 0≤aav:=by dsimp only [aav];positivity
  have had : 0≤aad:=by dsimp only [aad];positivity
  have har : 0≤aar:=by dsimp only [aar];positivity
  have hae : 0≤aae:=by dsimp only [aae];positivity
  have haq : 0≤aaq:=by dsimp only [aaq];positivity
  have hte : 0≤te:=by dsimp only [te];positivity
  have htb : 0≤tb:=by dsimp only [tb,alpha];positivity
  have ht0 : 0≤t0:=by dsimp only [t0,alpha];positivity
  have hEβm : Measurable Eβ:=by
    exact (((((measurable_const.add (measurable_const.mul (hVm.mono (ℱ.le 0) le_rfl))).add
      (measurable_const.mul (hDm.mono (ℱ.le 0) le_rfl))).add (measurable_const.mul (measurable_const.max hRm))).add
      (measurable_const.mul hELm)).add ((measurable_const.mul (((hDm.mono (ℱ.le 0) le_rfl).add_const 1).pow_const 2)).div (hLm.mono (ℱ.le 0) le_rfl))).piecewise ((ℱ.le 0) _ hBase) measurable_const
  have hEβn (ω : Ω) : 0≤Eβ ω:=by
    by_cases he : ω∈Base
    · rw [show Eβ ω=aa0+aav*V 0 ω+aad*D0 ω+aar*max 0 (R ω)+aae*EL ω+aaq*(D0 ω+1)^2/L ω from Set.piecewise_eq_of_mem Base _ _ he]
      have hv0:=hVn ω he.1
      have hd0:=hDn ω he.1
      have hl0:=(hLp ω he.1).le
      have hel0:=hELn ω
      positivity
    · simp only [Eβ,Set.piecewise_eq_of_notMem Base _ _ he,le_refl]
  refine ⟨Eβ,hEβm,hEβn,?_⟩
  intro ε η hε hη
  obtain ⟨ζsmall,Lsmall,hζsmall,hζsmall1,hLsmall,hAbsorb⟩:=b3_common_remainder_absorption aa0 aav aad aar aae aaq te tb t0
    ha0 hav had har hae haq hte htb ht0 ε hε
  obtain ⟨Lone,ζone,hLone,hζone,hOne⟩:=hAccuracy ζsmall (η/4) hζsmall (by positivity)
  obtain ⟨Ltwo,hLtwo,hTwo⟩:=hRprob ζsmall hζsmall (η/4) (by positivity)
  let Lstar:=max Lone (max Lsmall Ltwo)
  let ζ:=min ζone ζsmall
  let Entry : Set Ω:={ω|ω∈E ∧ Lstar≤L ω ∧ D0 ω/L ω≤ζ}
  have hEntry : MeasurableSet[ℱ 0] Entry:=hE.inter ((measurableSet_le measurable_const hLm).inter (measurableSet_le (hDm.div hLm) measurable_const))
  have hEntryBase (ω : Ω) (he : ω∈Entry) : ω∈Base:=by
    have hd: D0 ω≤ζ*L ω:=(div_le_iff₀ (hLp ω he.1)).mp he.2.2
    exact ⟨he.1,hd.trans (by nlinarith only [mul_le_mul_of_nonneg_right ((min_le_right ζone ζsmall).trans hζsmall1) (hLp ω he.1).le])⟩
  obtain ⟨hELm',hELn',G1,hG1,hEntryOne,hP1,hGood1⟩:=hOne ℱ hTropp E s₀ r w H L hE hI hsm hr hrY hw hmean hvar hhigh hHm hLm hLK hHL hprior
  have hEntryOneSub (ω : Ω) (he : ω∈Entry) : ω∈{ω|ω∈E ∧ Lone≤L ω ∧ D0 ω/L ω≤ζone}:=
    ⟨he.1,(le_max_left _ _).trans he.2.1,he.2.2.trans (min_le_left _ _)⟩
  have hP1' : ∀ᵐω∂μ,ω∈Entry→1-η/4≤μ[G1.indicator (fun _=>(1:ℝ))|ℱ 0] ω:=by
    filter_upwards [hP1] with ω hp
    intro he
    exact hp (hEntryOneSub ω he)
  obtain ⟨G2,hG2,hP2,hGood2⟩:=hIdeal ℱ r w hw hvar hhigh hrY
  obtain ⟨hBadAux,hPAux⟩:=hAux ℱ s₀ r w E hE hsm hI hr (fun j ω _=>hrY j ω) hw hmean hvar hhigh
    (fun ω he x=>by
      have h:=hprior ω he x
      rw [coordinate_square_euclidean] at h
      exact (le_mul_of_one_le_left (sq_nonneg _) (hL1 ω he)).trans h)
  let BadAux : Set Ω:={ω|ω∈E ∧ ∃T : ℕ,(∑t∈Finset.range T,
    ‖WithLp.toLp 2 (projectedAuxiliaryScore ES F c M0 w rr t ω)‖^2)<cAux*Real.log (1+(T:ℝ)/(1+‖euclideanOperator (M0 ω)‖))-Raux}
  let BadR : Set Ω:={ω|ω∈Base ∧ ζsmall*L ω<R ω}
  have hBadR : MeasurableSet BadR:=((ℱ.le 0) _ hBase).inter (measurableSet_lt (measurable_const.mul (hLm.mono (ℱ.le 0) le_rfl)) hRm)
  have hP3 : ((fun _=>1-η0/4)≤ᵐ[μ]μ[BadAuxᶜ.indicator (fun _=>(1:ℝ))|ℱ 0]):=by
    have hc:=@Paper002.conditional_complement Ω (ℱ 0) mΩ μ _ (ℱ.le 0) BadAux hBadAux
    filter_upwards [hc,hPAux] with ω hc hp
    rw [hc]
    change μ[BadAux.indicator (fun _=>(1:ℝ))|ℱ 0] ω≤η0/4 at hp
    linarith
  have hP4 : ∀ᵐω∂μ,ω∈Entry→1-η/4≤μ[BadRᶜ.indicator (fun _=>(1:ℝ))|ℱ 0] ω:=by
    have hc:=@Paper002.conditional_complement Ω (ℱ 0) mΩ μ _ (ℱ.le 0) BadR hBadR
    filter_upwards [hc,hTwo] with ω hc hp
    intro he
    rw [hc]
    have hh:=hp (hEntryBase ω he) ((le_max_right Lsmall Ltwo).trans ((le_max_right Lone (max Lsmall Ltwo)).trans he.2.1))
    linarith
  have hP12:=conditional_intersection_on_initial_event μ (ℱ 0) (ℱ.le 0) G1 G2 Entry hG1 hG2 (η/4) (η0/4) hP1' hP2
  have hP123:=conditional_intersection_on_initial_event μ (ℱ 0) (ℱ.le 0) (G1∩G2) BadAuxᶜ Entry (hG1.inter hG2) hBadAux.compl (η/4+η0/4) (η0/4) hP12 hP3
  have hP:=conditional_intersection_on_entry_pair μ (ℱ 0) (ℱ.le 0) ((G1∩G2)∩BadAuxᶜ) BadRᶜ Entry ((hG1.inter hG2).inter hBadAux.compl) hBadR.compl
    (η/4+η0/4+η0/4) (η/4) hP123 hP4
  have hPbudget:=conditional_intersection_on_entry_pair μ (ℱ 0) (ℱ.le 0) G1 BadRᶜ Entry hG1 hBadR.compl (η/4) (η/4) hP1' hP4
  have hBudgetSmall : ∀ᵐω∂μ,ω∈G1∩BadRᶜ→ω∈Entry→Eβ ω≤ε*L ω:=by
    filter_upwards [hGood1,hRn] with ω hgood hrn
    intro hg he
    have hrnn : (0:ℝ)≤R ω:=hrn
    have heBase:=hEntryBase ω he
    have hgoodB:=hgood hg.1 (hEntryOneSub ω he)
    have hELsmall : EL ω≤ζsmall*L ω:=hgoodB.1
    have hRsmall : R ω≤ζsmall*L ω:=le_of_not_gt (fun h=>hg.2 ⟨heBase,h⟩)
    have hDsmall : D0 ω≤ζsmall*L ω:=((div_le_iff₀ (hLp ω he.1)).mp he.2.2).trans
      (mul_le_mul_of_nonneg_right (min_le_right ζone ζsmall) (hLp ω he.1).le)
    have hAbs:=hAbsorb (L ω) (D0 ω) (V 0 ω) (R ω) (EL ω)
      ((le_max_left Lsmall Ltwo).trans ((le_max_right Lone (max Lsmall Ltwo)).trans he.2.1))
      (hDn ω he.1) (hVn ω he.1) (hVD ω he.1) hrnn (hELn ω) hDsmall hRsmall hELsmall
    have hEbEq : Eβ ω=aa0+aav*V 0 ω+aad*D0 ω+aar*R ω+aae*EL ω+aaq*(D0 ω+1)^2/L ω:=by
      simp only [Eβ,Set.piecewise_eq_of_mem Base _ _ heBase,max_eq_right hrnn]
    simpa only [hEbEq] using hAbs.1
  refine ⟨Lstar,ζ,hLone.trans (le_max_left _ _),lt_min hζone hζsmall,G1∩BadRᶜ,hG1.inter hBadR.compl,?_,hBudgetSmall,
    ((G1∩G2)∩BadAuxᶜ)∩BadRᶜ,
    ((hG1.inter hG2).inter hBadAux.compl).inter hBadR.compl,hEntry,?_,?_⟩
  · filter_upwards [hPbudget] with ω hp
    intro he
    have hh:=hp he
    linarith
  · filter_upwards [hP] with ω hp
    intro he
    have hh:=hp he
    linarith
  · filter_upwards [hGood1,hJfin,hXfin,hJn,hXn,hRn,hReq] with ω hgood hj hx hjn hxn hrn hreq
    intro hg he
    have hrnn : (0:ℝ)≤R ω:=hrn
    have heBase:=hEntryBase ω he
    have hgoodB:=hgood hg.1.1.1 (hEntryOneSub ω he)
    have hELsmall : EL ω≤ζsmall*L ω:=hgoodB.1
    have hRsmall : R ω≤ζsmall*L ω:=le_of_not_gt (fun h=>hg.2 ⟨heBase,h⟩)
    have hDsmall : D0 ω≤ζsmall*L ω:=((div_le_iff₀ (hLp ω he.1)).mp he.2.2).trans
      (mul_le_mul_of_nonneg_right (min_le_right ζone ζsmall) (hLp ω he.1).le)
    have hAbs:=hAbsorb (L ω) (D0 ω) (V 0 ω) (R ω) (EL ω)
      ((le_max_left Lsmall Ltwo).trans ((le_max_right Lone (max Lsmall Ltwo)).trans he.2.1))
      (hDn ω he.1) (hVn ω he.1) (hVD ω he.1) hrn (hELn ω) hDsmall hRsmall hELsmall
    have hEbEq : Eβ ω=aa0+aav*V 0 ω+aad*D0 ω+aar*R ω+aae*EL ω+aaq*(D0 ω+1)^2/L ω:=by
      simp only [Eβ,Set.piecewise_eq_of_mem Base _ _ heBase,max_eq_right hrnn]
    refine ⟨by simpa only [hEbEq] using hAbs.1,?_⟩
    intro N hball hgain hcompare
    have hballB (j : ℕ) (hj : j<N) : ‖ee j ω‖≤δB:=by
      have hh:=coordinate_norm_square_domination (ee j ω)
      rw [coordinate_square_euclidean] at hh
      have hp:=hball j hj
      have hpacked : ‖ee j ω‖≤‖WithLp.toLp 2 (e j ω)‖:=by nlinarith only [hh,norm_nonneg (ee j ω),norm_nonneg (WithLp.toLp 2 (e j ω))]
      exact hpacked.trans (hp.trans (min_le_left _ _))
    have hData:=hgoodB.2 N hballB hgain hcompare
    have hIdealData:=hGood2 ω hg.1.1.2 (L ω) (hL1 ω he.1)
    have hsmallSrc (j : ℕ) (hj : j<N) : ‖WithLp.toLp 2 (e j ω)‖≤δsrc:=(hball j hj).trans (min_le_right _ _)
    have hnoise (n : ℕ) : Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth 0 (fun j=>w j ω) n) 0=
        ES*ᵥlinearNoiseRun F c (fun j (_ : Unit)=>w j ω) n ():=by
      simpa only [ES,strong_embedding_action] using source_actual_noise_coordinates_all_dimensions p q (a+1) k truth D Ac Bc (D*Bc) (Or.inr hp)
        hmodelA hmodelB rfl hminaeval hb hAc hA hB hsize S hS W hW (fun j=>w j ω) n
    have hdd (n : ℕ) : Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n-
        Paper002.closedPhi p q (fixedStateRun p q truth truth (fun j=>r j ω) 0 n) (r n ω)-
        Paper002.closedPhi p q (fixedStateRun p q truth truth 0 (fun j=>w j ω) n) 0)=
        Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n-
        (ES*ᵥlinearNoiseRun F c w n ω+rr n ω):=by
      simpa only [source_noise_run_pathwise] using source_actual_deviation_noise_bridge p q (a+1) k truth D Ac Bc (D*Bc) (Or.inr hp)
        hmodelA hmodelB rfl hminaeval hb hAc hA hB hsize S hS W hW (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
    dsimp only [Γ,ES,rr] at hdd
    have hDenergy (t : ℕ) (ht : t≤N) :
        (∑j∈Finset.range t,‖WithLp.toLp 2 (Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j-
          (ES*ᵥlinearNoiseRun F c w j ω+rr j ω))‖^2)≤Cd*(1+2*C)*(D0 ω+Real.log (1+(t:ℝ)/H ω)):=by
      simpa only [coordinate_square_euclidean,source_noise_run_pathwise] using (hData.1.1 t ht).2.1
    have hCCeq (t : ℕ) : referenceCross (fun j : Fin t=>linearNoiseRun F c w j.val ω) (fun j=>rr j.val ω)=
        ∑j∈Finset.range t,Matrix.vecMulVec (linearNoiseRun F c w j ω) (rr j ω):=by
      exact Fin.sum_univ_eq_sum_range (fun j : ℕ=>Matrix.vecMulVec (linearNoiseRun F c w j ω) (rr j ω)) t
    have hVzero : V 0 ω=Paper002.energy (s₀ ω).1.2 ((s₀ ω).1.1-truth):=by simpa only [run,Paper002.closedRun] using hVeq 0 ω
    -- All remaining steps apply the already checked actual pathwise B.3 theorem.
    have hPathData:=hPath (s₀ ω) (hI ω he.1) (fun j=>r j ω) (fun j=>w j ω)
      (fun j=>linearNoiseRun F c (fun j (_ : Unit)=>w j ω) j ())
      (L ω) (H ω) (D0 ω) (J ω) (X ω) Raux (EL ω) N (fun _=>Bmatrix ω)
      (hL1 ω he.1) (hHL ω he.1) (hDn ω he.1) heBase.2 hjn hxn hRaux (hELn ω) (fun j=>hrY j ω)
      (fun x=>by simpa only [coordinate_square_euclidean] using hprior ω he.1 x)
      (fun t=>hRentry t ω he.1)
      (by simpa only [source_noise_run_pathwise] using hIdealData.1)
      (by simpa only [source_noise_run_pathwise] using hIdealData.2.1)
      (hhist ω he.1) hnoise
      (fun t _=>by simpa only [source_noise_run_pathwise] using hIdealData.2.2 t) hsmallSrc
      (fun t ht=>by
        have hh:=(hData.1.1 t ht).1
        change V t ω+(∑j∈Finset.range t,(Paper002.closedResidual p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j)^2)≤2*C*(D0 ω+Real.log (1+(t:ℝ)/H ω)) at hh
        rw [hVeq] at hh
        exact hh)
      (fun t ht=>by
        simpa only [source_noise_run_pathwise] using hDenergy t ht)
      (fun t ht=>by
        have hh:=hj heBase t (fun j hj=>by
          simpa only [Γ,ES,rr,hdd] using hDenergy (j+1) (by omega))
        simpa only [Γ,ES,rr,hdd,source_noise_run_pathwise] using hh)
      (fun t ht=>by
        have hh:=hx heBase t (fun j hj=>hballB j (by omega)) (fun j hj=>hgain j (by omega)) (fun j hj=>hcompare j (by omega))
          (fun j hj=>by
            have hd:=(hData.1.1 j (by omega)).1
            exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i hi=>sq_nonneg _))) hd)
        simpa only [hCCeq,ES,M0,rr,Γ,e,ee,run,source_noise_run_pathwise] using hh)
      (fun t ht=>by
        have hh : cAux*Real.log (1+(t:ℝ)/(H ω))-Raux≤∑j∈Finset.range t,‖WithLp.toLp 2 (projectedAuxiliaryScore ES F c M0 w rr j ω)‖^2:=by
          apply le_of_not_gt
          intro h
          apply hg.1.2
          refine ⟨he.1,t,?_⟩
          simpa only [hclock ω he.1] using h
        simpa only [projectedAuxiliaryScore,GramCov.AuxiliaryCovariance.auxiliaryScore,GramCov.AuxiliaryCovariance.idealRegressor,Matrix.mulVec_mulVec,ES,M0,rr,Γ,source_noise_run_pathwise] using hh)
      (fun t ht=>by
        have hd:=hgoodB.2 t (fun j hj=>hballB j (by omega)) (fun j hj=>hgain j (by omega)) (fun j hj=>hcompare j (by omega))
        simpa only [source_annihilator_parameter_map_compatibility,source_causal_reference_compatibility] using hd.2.2)
      (fun t ht=>by
        have hd:=hgoodB.2 t (fun j hj=>hballB j (by omega)) (fun j hj=>hgain j (by omega)) (fun j hj=>hcompare j (by omega))
        have hh:=add_le_add_left hd.2.1 (Bmatrix ω/2)
        simpa only [source_annihilator_parameter_map_compatibility,source_causal_reference_compatibility] using hh)
      (by
        have hh:=hAbs.2
        rw [hreq,hVzero] at hh
        convert hh using 1 <;> dsimp only [te,tb,t0,alpha,aa0,aav,aad,aar,aae,aaq,den,edge,shift] <;> ring)
    have hPairEq : Eβ ω=
        (Raux+16*Paper002.energy (s₀ ω).1.2 ((s₀ ω).1.1-truth)+8*(J ω+X ω)+
        96*(Kinv^2*(Creg*(1+2*C))*(2*C))*(D0 ω+1)^2/L ω+48*Cphi*Kinv^2*δsrc^2*(Creg*(1+2*C))*D0 ω)/(8*(1+Kinv^2*Cxi^2))+
        U*D0 ω+2*EL ω/(cjoint*cg)+(edge:ℝ)*δinfo^2:=by
      rw [hEbEq,hreq,hVzero]
      change _=(Raux+16*Paper002.energy (s₀ ω).1.2 ((s₀ ω).1.1-truth)+8*(J ω+X ω)+_+_)/_+_+_+_
      dsimp only [aa0,aav,aad,aar,aae,aaq,den,run,Paper002.closedRun]
      ring
    dsimp only [edge] at hPairEq
    simpa only [←hPairEq,ES,e,ee,M,BB,M0,rr,run] using And.intro (hPathData.2.1 N le_rfl) hPathData.2.2

end GramCov.RecordMeasure
