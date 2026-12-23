import Paper.SourceB1B2JointTail
import Paper.SourceAnnihilatorCovariance
import Paper.SourceJointPrincipalBound
import Paper.SourceAnnihilatorRepresentation
import Paper.SourceAnnihilatorReference
import Paper.SourceB1B2JointBudget
import Paper.ConditionalBudgetTail
import Paper.StoppedRemainderSeries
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

theorem source_annihilator_complete {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q m k : ℕ) (hp : 1≤p) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc) (hDdeg : D.natDegree≤k)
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
    ∃δcov cr Cr cs Cs cw Cw Mnoise Kprior C Cd cjoint cg δcomp : ℝ,∃Rslow : ℝ→ℝ,0<δcov ∧ 0<cr ∧ 0<Cr ∧ 0<cs ∧ 0<Cs ∧ 0<cw ∧ 0<Cw ∧ 0<Mnoise ∧ 1≤Kprior ∧ 0≤C ∧ 0≤Cd ∧ 0<cjoint ∧ 0<cg ∧ 0<δcomp ∧ Measurable Rslow ∧
      (∀x,0≤Rslow x) ∧ Filter.Tendsto Rslow Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun x=>Rslow x/x) Filter.atTop (nhds 0) ∧
      (∀e : Coordinates m (k+1),‖e‖≤δcov→
      ‖euclideanOperator (frozenComparisonNoise p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (coordinateVector e))‖≤Mnoise ∧
      let f:=coordinateVector e
      let C:=frozenComparisonNoise p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap f
      let Q:=C*Cᵀ
      (cr*‖e.1‖^2≤f ⬝ᵥ(Q*ᵥf) ∧ f ⬝ᵥ(Q*ᵥf)≤Cr*‖e.1‖^2) ∧
      (∀x : EuclideanSpace ℝ (Fin m),cs*‖x‖^2≤Fin.append (WithLp.ofLp x) 0 ⬝ᵥ(Q*ᵥFin.append (WithLp.ofLp x) 0) ∧
        Fin.append (WithLp.ofLp x) 0 ⬝ᵥ(Q*ᵥFin.append (WithLp.ofLp x) 0)≤Cs*‖x‖^2) ∧
      (∀y : EuclideanSpace ℝ (Fin (k+1)),cw*‖e.1‖^2*‖y‖^2≤Fin.append 0 (WithLp.ofLp y) ⬝ᵥ(Q*ᵥFin.append 0 (WithLp.ofLp y)) ∧
        Fin.append 0 (WithLp.ofLp y) ⬝ᵥ(Q*ᵥFin.append 0 (WithLp.ofLp y))≤Cw*‖e.1‖^2*‖y‖^2)) ∧
      (∀(r : ℕ→ℝ) (n : ℕ),
    let rr:=fun j=>(sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
    frozenComparisonReference p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (natInnovationSignal r) (n:ℤ)=
      fun i=>polynomialFilter (D*Bc) (natInnovationSignal (fun j=>rr j i)) (n:ℤ)) ∧
      ∀c0 : ℝ,0<c0→∃δbase σ : ℝ,0<δbase ∧ 0<σ ∧ σ<1 ∧
      let δ:=min δbase δcov
      ∀ε ηprob : ℝ,0<ε→0<ηprob→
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
      let mref:=fun t ω=>frozenComparisonReference p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (natInnovationSignal (fun i=>r i ω)) (t:ℤ)
      let CC:=fun t ω=>frozenComparisonNoise p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (coordinateVector (e (t-(p+(q+1)-1)) ω))
      let Prefix:=fun N ω=>(∀j<N,‖e j ω‖≤δ) ∧ (∀j<N,Paper002.closedGain p q (run j ω)≠0) ∧
        (∀j<N,∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))
      let PrefixBase:=fun N ω=>(∀j<N,‖e j ω‖≤δbase) ∧ (∀j<N,Paper002.closedGain p q (run j ω)≠0) ∧
        (∀j<N,∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))
      let zetaEnergy:=fun t ω=>(zeta t ω).2^2+∑i,(zeta t ω).1 i^2
      let Bzeta:=prefixErrorBudget PrefixBase zetaEnergy (2*(p+(q+1)))
      let Bmatrix:=matrixComparisonBudget (m+(k+1)+1) (2*(p+(q+1)))
        (sourceFrozenComparisonRow p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (2*δcomp) cjoint
          (fun z ω=>natInnovationSignal (fun i=>r i ω) z) (fun j ω=>WithLp.toLp 2 (coordinateVector (e j ω))) w)
      let EL:=fun ω=>Bmatrix ω/2+Bzeta ω
      (∀ω∈E,∀x,L ω*coordinateSquare x≤x ⬝ᵥ(A0 ω*ᵥx))→
      Measurable EL ∧ (∀ω,0≤EL ω) ∧
      (∀t : ℕ,2*(p+(q+1))≤t→
        Measurable[F (t-(p+(q+1)-1))] (fun ω (i : Fin (m+(k+1))) (j : Fin (p+(q+1)-1))=>CC t ω i j) ∧ Measurable[F 0] (mref t) ∧
        ∀ω : Ω,
        actualFilteredCoordinate p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (fun j=>coordinateVector (e j ω))
          (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
          (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) t=
          mref t ω+CC t ω*ᵥ(fun i : Fin (p+(q+1)-1)=>w (t-(p+(q+1)-1)+i.val) ω)+(zeta t ω).1 ∧
        actualFilteredResidual p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (fun j=>coordinateVector (e j ω))
          (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
          (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (natInnovationSignal (fun i=>r i ω)) t=
          -(coordinateVector (e (t-(p+(q+1)-1)) ω) ⬝ᵥ(mref t ω+CC t ω*ᵥ(fun i : Fin (p+(q+1)-1)=>w (t-(p+(q+1)-1)+i.val) ω)))+(zeta t ω).2) ∧
      ∃G : Set Ω,MeasurableSet G ∧ MeasurableSet[F 0] Entry ∧
        (∀ᵐω∂μ,ω∈Entry→1-ηprob≤μ[G.indicator (fun _=>(1:ℝ))|F 0] ω) ∧
        (∀ᵐω∂μ,ω∈Entry→μ[({v | ∃N : ℕ,Prefix N v ∧ ε*L v<(∑t∈Finset.Ico (2*(p+(q+1))) N,zetaEnergy t v)}).indicator (fun _=>(1:ℝ))|F 0] ω≤ηprob) ∧
        ∀ᵐω∂μ,ω∈G→ω∈Entry→EL ω≤ε*L ω ∧ (∀N : ℕ,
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
            cjoint (Bmatrix ω) (2*(p+(q+1))) N ∧
          (∀x : Vec (m+(k+1)),(cjoint/2)*(∑t∈Finset.Ico (2*(p+(q+1))) N,((x ⬝ᵥmref t ω)^2+x ⬝ᵥ((CC t ω*(CC t ω)ᵀ)*ᵥx)))-EL ω*coordinateSquare x≤
            ∑t∈Finset.Ico (2*(p+(q+1))) N,(x ⬝ᵥactualFilteredCoordinate p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (fun j=>coordinateVector (e j ω))
              (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
              (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) t)^2) ∧
          cg*(∑t∈Finset.Ico (2*(p+(q+1))) N,‖(e (t-(p+(q+1)-1)) ω).1‖^2)-EL ω≤
            ∑t∈Finset.Ico (2*(p+(q+1))) N,(actualFilteredResidual p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (fun j=>coordinateVector (e j ω))
              (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
              (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (natInnovationSignal (fun i=>r i ω)) t)^2) ∧ ((∀N : ℕ,Prefix N ω)→
          Summable (fun t=>if 2*(p+(q+1))≤t then zetaEnergy t ω else 0) ∧
          (∑'t,if 2*(p+(q+1))≤t then zetaEnergy t ω else 0)≤Bzeta ω) := by
  classical
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let Tmap:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
  have hD : D≠0:=by
    intro hd
    have hh:=hmin 0 (by simp)
    simp only [hd,zero_mul,Polynomial.map_zero,Polynomial.eval_zero,ne_eq,not_true_eq_false] at hh
  have hBfn : ∀z : ℂ, ‖z‖≤1 →
      ((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0:=by
    intro z hz
    have hh:=hmin z hz
    rw [←hmodelB,input_polynomial_ofFn] at hh
    exact hh
  have hb : truth (Fin.natAdd p 0)≠0:=by
    have hz:=hBfn 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero,trueInputCoefficients] using hz
  obtain ⟨δcov,cr,Cr,cs,Cs,cw,Cw,hδcov,hcr,hCr,hcs,hCs,hcw,hCw,hCov⟩:=source_annihilator_covariance_blocks p q m k D Ac Bc hD hDdeg hAc hA hB hsize S hS W hW
  obtain ⟨Mnoise,hMnoise,hNoise⟩:=source_annihilator_noise_matrix_bounded p q m k D Ac Bc S W δcov hδcov.le
  obtain ⟨Kprior,C,Cd,cjoint,δcomp,Rslow,hKprior,hC,hCd,hcjoint,hδcomp,hRm,hRn,hRt,hRratio,hAll⟩:=source_local_energy_annihilator_tail_bundle μ p q m k hp truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY κ s K γ hκ hs hs4 hK hγ hγs
  obtain ⟨cg,hcg,hPrincipal⟩:=source_actual_joint_principal_common_bound p q m k D Ac Bc hD hDdeg hAc hA hB hsize S hS W hW cjoint hcjoint
  refine ⟨δcov,cr,Cr,cs,Cs,cw,Cw,Mnoise,Kprior,C,Cd,cjoint,cg,δcomp,Rslow,hδcov,hcr,hCr,hcs,hCs,hcw,hCw,hMnoise,hKprior,hC,hCd,hcjoint,hcg,hδcomp,hRm,hRn,hRt,hRratio,?_,?_,?_⟩
  · intro e he
    exact ⟨hNoise e he,hCov e he⟩
  · intro r n
    exact source_annihilator_reference_identity p q m k truth D Ac Bc hmodelA hmodelB hb S W r n
  · intro c0 hc0
    obtain ⟨δbase,σ,hδbase,hσ,hσ1,hAccuracy⟩:=hAll c0 hc0
    refine ⟨δbase,σ,hδbase,hσ,hσ1,?_⟩
    dsimp only
    intro ε ηprob hε hη
    obtain ⟨Lstar,ζ,hLstar,hζ,hApply⟩:=hAccuracy ε ηprob hε hη
    refine ⟨Lstar,ζ,hLstar,hζ,?_⟩
    intro F hTropp E s₀ r w H L hE hI hsm hr hrb hw hmean hvar hhigh hHm hLm hLK hHL hprior
    obtain ⟨hELMeas,hELNonneg,G,hG,hEntry,hP,hTailBase,hGood⟩:=hApply F hTropp E s₀ r w H L hE hI hsm hr hrb hw hmean hvar hhigh hHm hLm hLK hHL hprior
    let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
    let e:=fun j ω=>canonicalError p q m k truth (run j ω).1.1 Ac Bc S W hbij
    let M:=fun j ω=>Γᵀ*(run j ω).1.2*Γ
    let V:=fun j ω=>coordinateVector (e j ω) ⬝ᵥ(M j ω*ᵥcoordinateVector (e j ω))
    let Mstar:=fun ω=>‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2
    let D0:=fun ω=>1+V 0 ω+Mstar ω+Rslow (L ω)+Real.log (H ω/L ω)
    let Entry : Set Ω:={ω | ω∈E ∧ Lstar≤L ω ∧ D0 ω/L ω≤ζ}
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
    let PrefixBase:=fun N ω=>(∀j<N,‖e j ω‖≤δbase) ∧ (∀j<N,Paper002.closedGain p q (run j ω)≠0) ∧
      (∀j<N,∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))
    let Prefix:=fun N ω=>(∀j<N,‖e j ω‖≤min δbase δcov) ∧ (∀j<N,Paper002.closedGain p q (run j ω)≠0) ∧
      (∀j<N,∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))
    let zeta:=fun t ω=>actualAnnihilatorRemainderPair p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (fun j=>coordinateVector (e j ω))
      (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
      (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (natInnovationSignal (fun i=>r i ω)) t
    let zetaEnergy:=fun t ω=>(zeta t ω).2^2+∑i,(zeta t ω).1 i^2
    let Bzeta:=prefixErrorBudget PrefixBase zetaEnergy (2*(p+(q+1)))
    let Bmatrix:=matrixComparisonBudget (m+(k+1)+1) (2*(p+(q+1)))
      (sourceFrozenComparisonRow p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (2*δcomp) cjoint
        (fun z ω=>natInnovationSignal (fun i=>r i ω) z) (fun j ω=>WithLp.toLp 2 (coordinateVector (e j ω))) w)
    let EL:=fun ω=>Bmatrix ω/2+Bzeta ω
    have hPrefixMeas (N : ℕ) : MeasurableSet {ω | Prefix N ω}:=source_local_prefix_measurable F p q m k truth Ac Bc S W hbij s₀ hsm r w hr hw H hHm (min δbase δcov) c0 N
    have hZetaMeas (t : ℕ) : Measurable (zeta t):=source_actual_remainder_pair_measurable F p q m k truth D Ac Bc hTrueA hTrueB S W hbij s₀ hsm r w hr hw t
    have hEnergyMeas (t : ℕ) : Measurable (zetaEnergy t):=(hZetaMeas t).snd.pow_const 2 |>.add
      (Finset.measurable_fun_sum Finset.univ (fun i hi=>((measurable_pi_apply i).comp (hZetaMeas t).fst).pow_const 2))
    let mref:=fun t ω=>frozenComparisonReference p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (natInnovationSignal (fun i=>r i ω)) (t:ℤ)
    let CC:=fun t ω=>frozenComparisonNoise p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) Tmap (coordinateVector (e (t-(p+(q+1)-1)) ω))
    let Bad : Set Ω:={v | ∃N : ℕ,Prefix N v ∧ ε*L v<(∑t∈Finset.Ico (2*(p+(q+1))) N,zetaEnergy t v)}
    have hBad : MeasurableSet Bad:=by
      simp only [Bad,Set.setOf_exists,Set.setOf_and]
      exact MeasurableSet.iUnion (fun N=>(hPrefixMeas N).inter
        (measurableSet_lt (measurable_const.mul (hLm.mono (F.le 0) le_rfl))
          (Finset.measurable_fun_sum _ (fun t ht=>hEnergyMeas t))))
    have hTail : ∀ᵐω∂μ,ω∈Entry→μ[Bad.indicator (fun _=>(1:ℝ))|F 0] ω≤ηprob:=by
      apply conditional_entry_bad_probability μ (F 0) (F.le 0) Entry G Bad hEntry hG hBad ηprob hP
      filter_upwards [hGood] with ω hg
      intro hω hentry hbad
      obtain ⟨N,hpref,hexceed⟩:=hbad
      have hh:=hg hω hentry
      have hz:=(hh.2.1 N (fun j hj=>(hpref.1 j hj).trans (min_le_left _ _)) hpref.2.1 hpref.2.2).2.1
      have hm : 0≤Bmatrix ω:=Nat.cast_nonneg _
      change (∑t∈Finset.Ico (2*(p+(q+1))) N,zetaEnergy t ω)≤Bzeta ω at hz
      have hel : Bmatrix ω/2+Bzeta ω≤ε*L ω:=hh.1
      linarith
    refine ⟨hELMeas,hELNonneg,?_,G,hG,hEntry,hP,hTail,?_⟩
    · intro t ht
      exact source_annihilator_representation_adapted F p q m k truth D Ac Bc hmodelA hmodelB hAc hTrueA hTrueB S W hbij s₀ hsm r w hr hw t (by omega)
    · filter_upwards [hGood] with ω hg
      intro hω hentry
      have hh:=hg hω hentry
      refine ⟨hh.1,?_,?_⟩
      · intro N hball hgain hMatrix
        have hbase:=hh.2.1 N (fun j hj=>(hball j hj).trans (min_le_left _ _)) hgain hMatrix
        have hEP : Bmatrix ω/2+(∑t∈Finset.Ico (2*(p+(q+1))) N,zetaEnergy t ω)≤EL ω:=by
          have hz : (∑t∈Finset.Ico (2*(p+(q+1))) N,zetaEnergy t ω)≤Bzeta ω:=hbase.2.1
          change _≤Bmatrix ω/2+Bzeta ω
          linarith
        have hPrin:=hPrincipal (fun j=>e j ω)
          (actualOutputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
          (actualInputSignal p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)) (natInnovationSignal (fun i=>r i ω)) N (Bmatrix ω) (EL ω) hbase.2.2 hEP
        exact ⟨hbase.1,hbase.2.1,hbase.2.2,hPrin.1,hPrin.2⟩
      · intro hNeverExit
        apply hh.2.2
        intro N
        have hpref:=hNeverExit N
        exact ⟨fun j hj=>(hpref.1 j hj).trans (min_le_left _ _),hpref.2.1,hpref.2.2⟩
end GramCov.LocalEnergy
