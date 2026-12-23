import Paper.SourceEntryWithRate
import Paper.SourceActualFreeze
import Paper.SourceActualJointBudget
import Paper.SourceStoppedRemainderData
import Paper.SourceRemainderIndex
import Paper.ConditionalEntryIntersection
set_option autoImplicit false
set_option maxHeartbeats 18000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open GramCov.GrowthState GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators ENNReal ProbabilityTheory Classical
namespace GramCov.LocalEnergy
open Paper002.Moment.BurstWindow

theorem source_local_energy_annihilator_joint_budget {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    ∃Kprior C Cd cjoint δcomp : ℝ,∃Rslow : ℝ→ℝ,1≤Kprior ∧ 0≤C ∧ 0≤Cd ∧ 0<cjoint ∧ 0<δcomp ∧ Measurable Rslow ∧
      (∀x,0≤Rslow x) ∧ Filter.Tendsto Rslow Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun x=>Rslow x/x) Filter.atTop (nhds 0) ∧
      ∀c0 : ℝ,0<c0→∃δ σ : ℝ,0<δ ∧ 0<σ ∧ σ<1 ∧ ∀ε ηprob : ℝ,0<ε→0<ηprob→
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
      let φ:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
      let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
      let V:=fun j ω=>coordinateVector (e j ω) ⬝ᵥ(M j ω*ᵥcoordinateVector (e j ω))
      let hh:=fun j ω=>Paper002.leverage (Paper002.information (A0 ω) (fun i=>φ i ω) j) (φ j ω)
      let eps:=fun j ω=>Paper002.closedResidual p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let eta:=fun j ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j-
        Paper002.closedPhi p q (fixedStateRun p q truth (run j ω).1.1 (fun i=>r i ω) (fun i=>w i ω) j) (r j ω))
      let z:=fun j ω=>linearNoiseRun (GramCov.RecordMeasure.sourceNoiseMatrix m Bc W)
        (GramCov.RecordMeasure.sourceNoiseImpulse m Bc W) (fun i (_ : Unit)=>w i ω) j ()
      let drow:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j-
        (strongEmbedding m (k+1)*ᵥz j ω+rr j ω)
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
      Measurable EL ∧ (∀ω,0≤EL ω) ∧
      ∃G : Set Ω,MeasurableSet G ∧ MeasurableSet[F 0] Entry ∧
        (∀ᵐω∂μ,ω∈Entry→1-ηprob≤μ[G.indicator (fun _=>(1:ℝ))|F 0] ω) ∧
        ∀ᵐω∂μ,ω∈G→ω∈Entry→EL ω≤ε*L ω ∧ ∀N : ℕ,
          (∀j<N,‖e j ω‖≤δ)→(∀j<N,Paper002.closedGain p q (run j ω)≠0)→
          (∀j<N,∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))→
          ((∀T≤N,V T ω+(∑j∈Finset.range T,(eps j ω)^2)≤2*C*(D0 ω+Real.log (1+(T:ℝ)/H ω)) ∧
            (∑j∈Finset.range T,coordinateSquare (drow j ω))≤Cd*(1+2*C)*(D0 ω+Real.log (1+(T:ℝ)/H ω)) ∧
            (∑j∈Finset.range T,coordinateSquare (eta j ω))≤ε*L ω ∧
            (∑j∈Finset.range (T-1),coordinateSquare (coordinateVector (e (j+1) ω-e j ω)))≤ε ∧
            (∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j ω)*ᵥcoordinateVector (e (j+1) ω-e j ω))*(noiseEnvelope σ w (j+(p+(q+1)-1)) ω)^2)≤ε*L ω) ∧
          (∀j<N,‖(e j ω).1‖^2≤C*(D0 ω+Real.log (1+(j:ℝ)/H ω))/(c0*(L ω+(j:ℝ))) ∧ hh j ω≤ε)) ∧
          (∑t∈Finset.Ico (2*(p+(q+1))) N,zetaEnergy t ω)≤Bzeta ω ∧
          actualJointPrincipalStatement p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (fun j=>coordinateVector (e j ω))
            (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
            (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (natInnovationSignal (fun i=>r i ω))
            cjoint (Bmatrix ω) (2*(p+(q+1))) N := by
  classical
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let Tmap:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
  obtain ⟨δfr,ρfr,hδfr,hρfr,hρfr1,hFreeze⟩:=source_actual_annihilator_freezing_bound p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY
  obtain ⟨cjoint,hcjoint,hJoint⟩:=source_actual_annihilator_single_joint_budget p q m k hp truth D Ac Bc hmodelA hmodelB hAc hTrueA hTrueB S W hbij
    δfr Y s K κ hδfr.le hY hs hK hκ
  obtain ⟨Kprior,C,Cd,Rslow,hKprior,hC,hCd,hRm,hRn,hRt,hRratio,hLocal⟩:=source_local_energy_on_initial_event_with_rate μ p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY κ s K γ ρfr hκ hs hs4 hK hγ hγs hρfr.le hρfr1
  refine ⟨Kprior,C,Cd,cjoint,δfr,Rslow,hKprior,hC,hCd,hcjoint,hδfr,hRm,hRn,hRt,hRratio,?_⟩
  intro c0 hc0
  obtain ⟨δB,σ,hδB,hσ,hσ1,hρσ,hAccuracy⟩:=hLocal c0 hc0
  obtain ⟨Cb,hCb,hFrozen⟩:=hFreeze σ hρσ hσ1
  refine ⟨min δB δfr,σ,lt_min hδB hδfr,hσ,hσ1,?_⟩
  intro ε ηprob hε hη
  let εin:=min 1 (ε/(4*(Cb+1)))
  have hεin : 0<εin:=lt_min zero_lt_one (div_pos hε (by positivity))
  have hεin1 : εin≤1:=min_le_left _ _
  have hbudget : Cb*εin≤ε/4:=by
    have hh:=(le_div_iff₀ (show 0<4*(Cb+1) by positivity)).mp (min_le_right 1 (ε/(4*(Cb+1))))
    change εin*(4*(Cb+1))≤ε at hh
    nlinarith only [hh,mul_nonneg hεin.le (show (0:ℝ)≤1 by norm_num)]
  obtain ⟨Lbase,ζ,hLbase,hζ,hB1⟩:=hAccuracy εin (ηprob/2) hεin (by positivity)
  obtain ⟨Rcap,hRcap,hB2⟩:=hJoint (ηprob/2) (by positivity)
  let Lstar:=max Lbase (max (2*Rcap/ε) (4/ε))
  refine ⟨Lstar,ζ,hLbase.trans (le_max_left _ _),hζ,?_⟩
  intro F hTropp E s₀ r w H L hE hI hsm hr hrb hw hmean hvar hhigh hHm hLm hLK hHL
  intro hprior
  obtain ⟨G1,hG1,hEntry1,hP1,hGood1⟩:=hB1 F E s₀ r w H L hE hI hsm hr (fun j ω hω=>hrb j ω) hw hmean hvar hhigh hHm hLm hLK hHL hprior (p+(q+1)-1)
  obtain ⟨hMatrixMeas,hMatrixNonneg,G2,hG2,hP2,hGood2⟩:=hB2 μ F hTropp s₀ r w hsm hr hrb hw hhigh hmean hvar
  let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let e:=fun j ω=>canonicalError p q m k truth (run j ω).1.1 Ac Bc S W hbij
  let M:=fun j ω=>Γᵀ*(run j ω).1.2*Γ
  let V:=fun j ω=>coordinateVector (e j ω) ⬝ᵥ(M j ω*ᵥcoordinateVector (e j ω))
  let Mstar:=fun ω=>‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2
  let D0:=fun ω=>1+V 0 ω+Mstar ω+Rslow (L ω)+Real.log (H ω/L ω)
  let Entry : Set Ω:={ω | ω∈E ∧ Lstar≤L ω ∧ D0 ω/L ω≤ζ}
  let Entry1 : Set Ω:={ω | ω∈E ∧ Lbase≤L ω ∧ D0 ω/L ω≤ζ}
  let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
  let φ:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let hh:=fun j ω=>Paper002.leverage (Paper002.information (A0 ω) (fun i=>φ i ω) j) (φ j ω)
  let eps:=fun j ω=>Paper002.closedResidual p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let eta:=fun j ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j-
    Paper002.closedPhi p q (fixedStateRun p q truth (run j ω).1.1 (fun i=>r i ω) (fun i=>w i ω) j) (r j ω))
  let z:=fun j ω=>linearNoiseRun (GramCov.RecordMeasure.sourceNoiseMatrix m Bc W)
    (GramCov.RecordMeasure.sourceNoiseImpulse m Bc W) (fun i (_ : Unit)=>w i ω) j ()
  let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
  let drow:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j-
    (strongEmbedding m (k+1)*ᵥz j ω+rr j ω)
  let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
  let Prefix:=fun N ω=>(∀j<N,‖e j ω‖≤min δB δfr) ∧ (∀j<N,Paper002.closedGain p q (run j ω)≠0) ∧
    (∀j<N,∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))
  let zeta:=fun t ω=>actualAnnihilatorRemainderPair p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (fun j=>coordinateVector (e j ω))
    (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
    (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (natInnovationSignal (fun i=>r i ω)) t
  let zetaEnergy:=fun t ω=>(zeta t ω).2^2+∑i,(zeta t ω).1 i^2
  let Bzeta:=prefixErrorBudget Prefix zetaEnergy (2*(p+(q+1)))
  let Bmatrix:=matrixComparisonBudget (m+(k+1)+1) (2*(p+(q+1)))
    (sourceFrozenComparisonRow p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (2*δfr) cjoint
      (fun z ω=>natInnovationSignal (fun i=>r i ω) z) (fun j ω=>WithLp.toLp 2 (coordinateVector (e j ω))) w)
  let EL:=fun ω=>Bmatrix ω/2+Bzeta ω
  have hPrefixMeas (N : ℕ) : MeasurableSet {ω | Prefix N ω}:=source_local_prefix_measurable F p q m k truth Ac Bc S W hbij s₀ hsm r w hr hw H hHm (min δB δfr) c0 N
  have hZetaMeas (t : ℕ) : Measurable (zeta t):=source_actual_remainder_pair_measurable F p q m k truth D Ac Bc hTrueA hTrueB S W hbij s₀ hsm r w hr hw t
  have hEnergyMeas (t : ℕ) : Measurable (zetaEnergy t):=(hZetaMeas t).snd.pow_const 2 |>.add
    (Finset.measurable_fun_sum Finset.univ (fun i hi=>((measurable_pi_apply i).comp (hZetaMeas t).fst).pow_const 2))
  have hBzetaMeas : Measurable Bzeta:=prefix_error_budget_measurable Prefix hPrefixMeas zetaEnergy hEnergyMeas _
  have hBzetaNonneg (ω : Ω) : 0≤Bzeta ω:=Nat.cast_nonneg _
  refine ⟨hMatrixMeas.div_const 2 |>.add hBzetaMeas,fun ω=>add_nonneg (div_nonneg (hMatrixNonneg ω) (by norm_num)) (hBzetaNonneg ω),?_⟩
  have hVm : Measurable[F 0] (V 0):=@initial_coordinate_energy_measurable Ω (F 0) p q m k truth Ac Bc S W hbij s₀ hsm
  have hMm : Measurable[F 0] Mstar:=(@euclidean_norm_measurable Ω (F 0) _ _ (@physical_history_measurable Ω (F 0) p q s₀ hsm)).pow_const 2
  have hDm : Measurable[F 0] D0:=(((measurable_const.add hVm).add hMm).add (hRm.comp hLm)).add ((hHm.div hLm).log)
  have hEntry : MeasurableSet[F 0] Entry:=hE.inter ((measurableSet_le measurable_const hLm).inter (measurableSet_le (hDm.div hLm) measurable_const))
  have hsub (ω : Ω) (hω : ω∈Entry) : ω∈Entry1:=⟨hω.1,(le_max_left Lbase (max (2*Rcap/ε) (4/ε))).trans hω.2.1,hω.2.2⟩
  have hP1' : ∀ᵐω∂μ,ω∈Entry→1-ηprob/2≤μ[G1.indicator (fun _=>(1:ℝ))|F 0] ω:=by
    filter_upwards [hP1] with ω hp
    intro hω
    exact hp (hsub ω hω)
  have hP:=conditional_intersection_on_initial_event μ (F 0) (F.le 0) G1 G2 Entry hG1 hG2 (ηprob/2) (ηprob/2) hP1' hP2
  refine ⟨G1∩G2,hG1.inter hG2,hEntry,?_,?_⟩
  · filter_upwards [hP] with ω hp
    intro hω
    have hh:=hp hω
    linarith
  · filter_upwards [hGood1] with ω hgood
    intro hω hentry
    have hL : 1≤L ω:=hKprior.trans ((hLbase.trans (le_max_left _ _)).trans hentry.2.1)
    have hL0 : 0≤L ω:=zero_le_one.trans hL
    have hεL : 0≤ε*L ω:=mul_nonneg hε.le hL0
    have hcap : ∀N : ℕ,Prefix N ω→(∑t∈Finset.Ico (2*(p+(q+1))) N,zetaEnergy t ω)≤Cb*εin*L ω:=by
      intro N hpref
      have hballB (j : ℕ) (hj : j<N) : ‖e j ω‖≤δB:=(hpref.1 j hj).trans (min_le_left _ _)
      have hballFr (j : ℕ) (hj : j<N) : ‖e j ω‖≤δfr:=(hpref.1 j hj).trans (min_le_right _ _)
      have hlocal:=hgood hω.1 (hsub ω hentry) N hballB hpref.2.1 hpref.2.2
      have hBud:=(hlocal.1 N le_rfl)
      have hfreeze:=hFrozen (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) N εin (L ω) hεin.le hεin1 hL (fun j=>hrb j ω)
        hballFr hpref.2.1 hBud.2.2.2.1 hBud.2.2.2.2 hBud.2.2.1
      exact (actual_remainder_pair_prefix p (q+1) (m+(k+1)) (2*(p+(q+1))) N (by omega) (1+D*Ac) (D*Bc) Tmap
        (fun j=>coordinateVector (e j ω)) (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
        (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (natInnovationSignal (fun i=>r i ω))).trans hfreeze
    have hZetaBudget:=prefix_error_budget_bound Prefix zetaEnergy (2*(p+(q+1))) ω (Cb*εin*L ω) (by positivity) hcap
    have hJointBudget:=hGood2 ω hω.2
    have hremSmall:=mul_le_mul_of_nonneg_right hbudget hL0
    have hscaleR : 2*Rcap≤ε*L ω:=by
      simpa only [mul_comm] using (div_le_iff₀ hε).mp ((le_max_left (2*Rcap/ε) (4/ε)).trans ((le_max_right Lbase _).trans hentry.2.1))
    have hscaleOne : 4≤ε*L ω:=by
      simpa only [mul_comm] using (div_le_iff₀ hε).mp ((le_max_right (2*Rcap/ε) (4/ε)).trans ((le_max_right Lbase _).trans hentry.2.1))
    refine ⟨?_,?_⟩
    · change Bmatrix ω/2+Bzeta ω≤ε*L ω
      have hz : Bzeta ω≤Cb*εin*L ω+1:=hZetaBudget.2.1
      have hm : Bmatrix ω≤Rcap:=hJointBudget.1
      nlinarith only [hz,hm,hremSmall,hscaleR,hscaleOne,hεL]
    · intro N hball hgain hMatrix
      have hlocal:=hgood hω.1 (hsub ω hentry) N (fun j hj=>(hball j hj).trans (min_le_left _ _)) hgain hMatrix
      have hεinLe : εin≤ε:=by
        have hcb:=mul_nonneg hεin.le hCb.le
        have hh:=(le_div_iff₀ (show 0<4*(Cb+1) by positivity)).mp (min_le_right 1 (ε/(4*(Cb+1))))
        change εin*(4*(Cb+1))≤ε at hh
        nlinarith only [hh,hcb,hεin.le]
      refine ⟨⟨?_,?_⟩,hZetaBudget.2.2 N ⟨hball,hgain,hMatrix⟩,hJointBudget.2 N (fun j hj=>(hball j hj).trans (min_le_right _ _))⟩
      · intro T hT
        have ht:=hlocal.1 T hT
        exact ⟨ht.1,ht.2.1,ht.2.2.1.trans (mul_le_mul_of_nonneg_right hεinLe hL0),ht.2.2.2.1.trans hεinLe,
          ht.2.2.2.2.trans (mul_le_mul_of_nonneg_right hεinLe hL0)⟩
      · intro j hj
        have ht:=hlocal.2 j hj
        exact ⟨ht.1,ht.2.trans hεinLe⟩
end GramCov.LocalEnergy
