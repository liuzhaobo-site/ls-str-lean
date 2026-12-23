import Paper.SourceB2SingleBudget
import Paper.SourceEntryWithRate
import Paper.SourceActualFreeze
import Paper.SourceActualJointBudget
import Paper.SourceStoppedRemainderData
import Paper.SourceRemainderIndex
import Paper.ConditionalEntryIntersection
import Paper.ConditionalBudgetTail
set_option autoImplicit false
set_option maxHeartbeats 18000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open GramCov.GrowthState GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators ENNReal ProbabilityTheory Classical
namespace GramCov.LocalEnergy
open Paper002.Moment.BurstWindow

theorem source_annihilator_true_remainder_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q m k : ℕ) (hp : 1≤p) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q+1)
    (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) (Y : ℝ) (hY : 0≤Y) (κ s K γ : ℝ)
    (hκ : 0<κ) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hγ : γ<1) (hγs : 1<γ*s/2) :
    let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let Tmap:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
    ∃Kprior cjoint δcomp : ℝ,∃Rslow : ℝ→ℝ,1≤Kprior ∧ 0<cjoint ∧ 0<δcomp ∧ Measurable Rslow ∧
      (∀x,0≤Rslow x) ∧ Filter.Tendsto Rslow Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun x=>Rslow x/x) Filter.atTop (nhds 0) ∧
      ∀c0 : ℝ,0<c0→∃δ : ℝ,0<δ ∧ ∀ε ηprob : ℝ,0<ε→0<ηprob→
      ∃Lstar ζentry : ℝ,Kprior≤Lstar ∧ 0<ζentry ∧
      ∀(F : Filtration ℕ mΩ),
      (∀a : Fin (p+(q+1)-1),NormalizedMatrixLowerBound μ (residueFiltration F ((2*(p+(q+1)))-(p+(q+1)-1)+a.val) (p+(q+1)-1)) (m+(k+1)+1))→
      ∀(E : Set Ω) (s₀ : Ω→Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ) (H L : Ω→ℝ),
      MeasurableSet[F 0] E→(∀ω∈E,(s₀ ω).1.2.PosDef)→Measurable[F 0] s₀→
      (∀j,Measurable[F 0] (r j))→(∀j ω,|r j ω|≤Y)→
      (∀j,Measurable[F (j+1)] (w j))→(∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)→
      (∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
      Measurable[F 0] H→Measurable[F 0] L→(∀ω∈E,Kprior≤L ω)→(∀ω∈E,L ω≤H ω)→
      let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let e:=fun j ω=>canonicalError p q m k truth (run j ω).1.1 Ac Bc S W hbij
      let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
      let M:=fun j ω=>Γᵀ*(run j ω).1.2*Γ
      let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
      let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
      let V:=fun j ω=>coordinateVector (e j ω) ⬝ᵥ(M j ω*ᵥcoordinateVector (e j ω))
      let Mstar:=fun ω=>‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2
      let D0:=fun ω=>1+V 0 ω+Mstar ω+Rslow (L ω)+Real.log (H ω/L ω)
      let Entry : Set Ω:={ω | ω∈E ∧ Lstar≤L ω ∧ D0 ω/L ω≤ζentry}
      let zeta:=fun t ω=>actualAnnihilatorRemainderPair p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (fun j=>coordinateVector (e j ω))
        (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
        (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (natInnovationSignal (fun i=>r i ω)) t
      let Prefix:=fun N ω=>(∀j<N,‖e j ω‖≤δ) ∧ (∀j<N,Paper002.closedGain p q (run j ω)≠0) ∧
        (∀j<N,∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))
      let zetaEnergy:=fun t ω=>(zeta t ω).2^2+∑i,(zeta t ω).1 i^2
      let Bzeta:=prefixErrorBudget Prefix zetaEnergy (2*(p+(q+1)))
      let Bmatrix:=matrixComparisonBudget (m+(k+1)+1) (2*(p+(q+1)))
        (sourceFrozenComparisonRow p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (2*δcomp) cjoint
          (fun z ω=>natInnovationSignal (fun i=>r i ω) z) (fun j ω=>WithLp.toLp 2 (coordinateVector (e j ω))) w)
      let EL:=fun ω=>Bmatrix ω/2+Bzeta ω
      (∀ω∈E,∀x,L ω*coordinateSquare x≤x ⬝ᵥ(A0 ω*ᵥx))→
      ∀ᵐω∂μ,ω∈Entry→
        μ[({v | ∃N : ℕ,Prefix N v ∧ ε*L v<(∑t∈Finset.Ico (2*(p+(q+1))) N,zetaEnergy t v)}).indicator (fun _=>(1:ℝ))|F 0] ω≤ηprob := by
  classical
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let Tmap:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
  obtain ⟨Kprior,cjoint,δcomp,Rslow,hKprior,hcjoint,hδcomp,hRm,hRn,hRt,hRratio,hAll⟩:=source_annihilator_single_error_budget μ p q m k hp truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY κ s K γ hκ hs hs4 hK hγ hγs
  refine ⟨Kprior,cjoint,δcomp,Rslow,hKprior,hcjoint,hδcomp,hRm,hRn,hRt,hRratio,?_⟩
  intro c0 hc0
  obtain ⟨δ,hδ,hAccuracy⟩:=hAll c0 hc0
  refine ⟨δ,hδ,?_⟩
  intro ε ηprob hε hη
  obtain ⟨Lstar,ζ,hLstar,hζ,hApply⟩:=hAccuracy ε ηprob hε hη
  refine ⟨Lstar,ζ,hLstar,hζ,?_⟩
  intro F hTropp E s₀ r w H L hE hI hsm hr hrb hw hmean hvar hhigh hHm hLm hLK hHL hprior
  obtain ⟨hELMeas,hELNonneg,G,hG,hEntry,hP,hGood⟩:=hApply F hTropp E s₀ r w H L hE hI hsm hr hrb hw hmean hvar hhigh hHm hLm hLK hHL hprior
  let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let e:=fun j ω=>canonicalError p q m k truth (run j ω).1.1 Ac Bc S W hbij
  let M:=fun j ω=>Γᵀ*(run j ω).1.2*Γ
  let V:=fun j ω=>coordinateVector (e j ω) ⬝ᵥ(M j ω*ᵥcoordinateVector (e j ω))
  let Mstar:=fun ω=>‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2
  let D0:=fun ω=>1+V 0 ω+Mstar ω+Rslow (L ω)+Real.log (H ω/L ω)
  let Entry : Set Ω:={ω | ω∈E ∧ Lstar≤L ω ∧ D0 ω/L ω≤ζ}
  let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
  let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
  let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
  let Prefix:=fun N ω=>(∀j<N,‖e j ω‖≤δ) ∧ (∀j<N,Paper002.closedGain p q (run j ω)≠0) ∧
    (∀j<N,∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))
  let zeta:=fun t ω=>actualAnnihilatorRemainderPair p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (fun j=>coordinateVector (e j ω))
    (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
    (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (natInnovationSignal (fun i=>r i ω)) t
  let zetaEnergy:=fun t ω=>(zeta t ω).2^2+∑i,(zeta t ω).1 i^2
  let Bzeta:=prefixErrorBudget Prefix zetaEnergy (2*(p+(q+1)))
  let Bmatrix:=matrixComparisonBudget (m+(k+1)+1) (2*(p+(q+1)))
    (sourceFrozenComparisonRow p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (2*δcomp) cjoint
      (fun z ω=>natInnovationSignal (fun i=>r i ω) z) (fun j ω=>WithLp.toLp 2 (coordinateVector (e j ω))) w)
  let EL:=fun ω=>Bmatrix ω/2+Bzeta ω
  have hPrefixMeas (N : ℕ) : MeasurableSet {ω | Prefix N ω}:=source_local_prefix_measurable F p q m k truth Ac Bc S W hbij s₀ hsm r w hr hw H hHm (δ) c0 N
  have hZetaMeas (t : ℕ) : Measurable (zeta t):=source_actual_remainder_pair_measurable F p q m k truth D Ac Bc hTrueA hTrueB S W hbij s₀ hsm r w hr hw t
  have hEnergyMeas (t : ℕ) : Measurable (zetaEnergy t):=(hZetaMeas t).snd.pow_const 2 |>.add
    (Finset.measurable_fun_sum Finset.univ (fun i hi=>((measurable_pi_apply i).comp (hZetaMeas t).fst).pow_const 2))
  have hBzetaMeas : Measurable Bzeta:=prefix_error_budget_measurable Prefix hPrefixMeas zetaEnergy hEnergyMeas _
  have hBzetaNonneg (ω : Ω) : 0≤Bzeta ω:=Nat.cast_nonneg _
  let Bad : Set Ω:={v | ∃N : ℕ,Prefix N v ∧ ε*L v<(∑t∈Finset.Ico (2*(p+(q+1))) N,zetaEnergy t v)}
  have hBad : MeasurableSet Bad:=by
    simp only [Bad,Set.setOf_exists,Set.setOf_and]
    exact MeasurableSet.iUnion (fun N=>(hPrefixMeas N).inter
      (measurableSet_lt (measurable_const.mul (hLm.mono (F.le 0) le_rfl))
        (Finset.measurable_fun_sum _ (fun t ht=>hEnergyMeas t))))
  apply conditional_entry_bad_probability μ (F 0) (F.le 0) Entry G Bad hEntry hG hBad ηprob hP
  filter_upwards [hGood] with ω hg
  intro hω hentry hbad
  obtain ⟨N,hpref,hexceed⟩:=hbad
  have hh:=hg hω hentry
  have hz:=(hh.2 N hpref.1 hpref.2.1 hpref.2.2).1
  have hm : 0≤Bmatrix ω:=Nat.cast_nonneg _
  change (∑t∈Finset.Ico (2*(p+(q+1))) N,zetaEnergy t ω)≤Bzeta ω at hz
  have hel : Bmatrix ω/2+Bzeta ω≤ε*L ω:=hh.1
  linarith
end GramCov.LocalEnergy
