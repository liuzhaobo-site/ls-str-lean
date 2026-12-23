import Paper.SourceLocalEntryThreshold
import Paper.SourceLocalSingleJointProbability

set_option autoImplicit false
set_option maxHeartbeats 10000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking GramCov.GrowthState Paper002.Moment.BurstWindow
open scoped BigOperators ENNReal ProbabilityTheory
namespace GramCov.LocalEnergy

theorem source_local_energy_single_budget_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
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
    (hκ : 0<κ) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hγ : γ<1) (hγs : 1<γ*s/2)
     :
    let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    ∃Kprior C Cd : ℝ,∃Rslow : ℝ→ℝ,1≤Kprior ∧ 0≤C ∧ 0≤Cd ∧ Measurable Rslow ∧
      (∀x,0≤Rslow x) ∧ Filter.Tendsto Rslow Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun x=>Rslow x/x) Filter.atTop (nhds 0) ∧
      ∀c : ℝ,0<c→∃δ σ : ℝ,0<δ ∧ 0<σ ∧ σ<1 ∧
        ∀ε ηprob : ℝ,0<ε→0<ηprob→∃Lstar ζentry : ℝ,Kprior≤Lstar ∧ 0<ζentry ∧
      ∀(F : Filtration ℕ mΩ) (s₀ : Ω→Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ) (H L : Ω→ℝ),
      (∀ω,(s₀ ω).1.2.PosDef)→Measurable[F 0] s₀→
      (∀j,Measurable[F 0] (r j))→(∀j ω,|r j ω|≤Y)→
      (∀j,Measurable[F (j+1)] (w j))→(∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)→
      (∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
      (∀ᵐω∂μ,∀j,Paper002.closedGain p q (Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j)≠0)→
      Measurable[F 0] H→Measurable[F 0] L→(∀ω,Kprior≤L ω)→(∀ω,L ω≤H ω)→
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
      let drow:=fun j ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j-
        Paper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)-
        Paper002.closedPhi p q (fixedStateRun p q truth truth 0 (fun i=>w i ω) j) 0)
      let Mstar:=fun ω=>‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2
      let D0:=fun ω=>1+V 0 ω+Mstar ω+Rslow (L ω)+Real.log (H ω/L ω)
      let Entry : Set Ω:={ω | Lstar≤L ω ∧ D0 ω/L ω≤ζentry}
      (∀ω x,L ω*coordinateSquare x≤x ⬝ᵥ(A0 ω*ᵥx))→∀b : ℕ,
      ∃G : Set Ω,MeasurableSet G ∧ MeasurableSet[F 0] Entry ∧
        (∀ᵐω∂μ,ω∈Entry→1-ηprob≤μ[G.indicator (fun _=>(1:ℝ))|F 0] ω) ∧
        ∀ᵐω∂μ,ω∈G→ω∈Entry→∀N : ℕ,
          (∀j<N,‖e j ω‖≤δ)→(∀j<N,Paper002.closedGain p q (run j ω)≠0)→
          (∀j<N,∀x : Vec (m+(k+1)),c*(x ⬝ᵥ(referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))→
          (∀T≤N,V T ω+(∑j∈Finset.range T,(eps j ω)^2)≤2*C*(D0 ω+Real.log (1+(T:ℝ)/H ω)) ∧
            (∑j∈Finset.range T,coordinateSquare (drow j ω))≤Cd*(1+2*C)*(D0 ω+Real.log (1+(T:ℝ)/H ω)) ∧
            (∑j∈Finset.range T,coordinateSquare (eta j ω))≤ε*L ω ∧
            (∑j∈Finset.range (T-1),coordinateSquare (coordinateVector (e (j+1) ω-e j ω)))≤ε ∧
            (∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j ω)*ᵥcoordinateVector (e (j+1) ω-e j ω))*(noiseEnvelope σ w (j+b) ω)^2)≤ε*L ω) ∧
          (∀j<N,‖(e j ω).1‖^2≤C*(D0 ω+Real.log (1+(j:ℝ)/H ω))/(c*(L ω+(j:ℝ))) ∧ hh j ω≤ε) := by
  classical
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  obtain ⟨Kprior,C,Cd,Rslow,hKprior,hC,hCd,hRm,hRn,hRt,hRratio,hTotal⟩:=source_local_energy_single_joint_probability μ p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY
    κ s K γ 1 hκ hs hs4 hK hγ hγs (by norm_num)
  refine ⟨Kprior,C,Cd,Rslow,hKprior,hC,hCd,hRm,hRn,hRt,hRratio,?_⟩
  intro c hc
  obtain ⟨δ,δtest,Cη,Cεe,Ee,Cεb,Eb,ρe,ρb,σ,Cn,Cr,Br,Ct,hδ,hδtest,hδtest',hCη,hCεe,hEe,hCεb,hEb,hρe,hρe1,hρb,hρb1,hσ,hσ1,hCn,hCr,hBr,hCt,hActualUniform⟩:=hTotal c hc
  refine ⟨δ,σ,hδ,hσ,hσ1,?_⟩
  intro ε ηprob hε hη
  obtain ⟨Lslow,hActual⟩:=hActualUniform (ε/8) (ηprob/4) (by positivity) (by positivity)
  let Bcoef:=(C/c)*1*(1+1/(1-γ))
  let Rcoef:=((c+C)/c^2)*1*C*(1+1/((1-γ)/2))*(1+(2:ℝ)^((1-γ)/2)*(1-γ)*(1+1/((1-γ)-(1-γ)/2)))
  let Cu:=3*(2*((c+C)/c^2)*Cn+c⁻¹*Cr^2/(1-ρb)+c⁻¹)
  have hCu : 0≤Cu:=by
    have hden : 0<1-ρb:=by linarith
    dsimp only [Cu];positivity
  obtain ⟨L0,ζentry,hL0,hζ,hFinite⟩:=local_joint_finite_entry_threshold γ (ε/8) (ηprob/4) 1 Bcoef Rcoef
    Cη Cεe Ee Cεb Eb ((m+(k+1):ℕ):ℝ) Cu Br ρb κ Ct s K σ ε ηprob hγ hγs (by norm_num) hε
    (by linarith) (by linarith) hCη hCu hCεb hEb (by positivity)
  refine ⟨max Kprior (max Lslow L0),ζentry,le_max_left _ _,hζ,?_⟩
  intro F s₀ r w H L hI hs₀ hr hrb hw hmean hvar hhigh hdefined hHm hLm hLK hHL hprior b
  let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let e:=fun j ω=>canonicalError p q m k truth (run j ω).1.1 Ac Bc S W hbij
  let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
  let M:=fun j ω=>Γᵀ*(run j ω).1.2*Γ
  let V:=fun j ω=>coordinateVector (e j ω) ⬝ᵥ(M j ω*ᵥcoordinateVector (e j ω))
  let Mstar:=fun ω=>‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2
  let D0:=fun ω=>1+V 0 ω+Mstar ω+Rslow (L ω)+Real.log (H ω/L ω)
  let B:=fun ω=>((C/c)*1*(D0 ω+1)*(1+1/(1-γ)))*(L ω)^(γ-1)
  let Rloss:=fun ω=>((c+C)/c^2)*1*C*(D0 ω+1)*(1+1/((1-γ)/2))*
    (1+(2:ℝ)^((1-γ)/2)*(1-γ)*(1+1/((1-γ)-(1-γ)/2)))*(L ω)^(γ-1)
  let Reta:=fun ω=>2*Cη*(Mstar ω+2*(ε/8)+2*(Cεe*(Ee+B ω)*((m+(k+1):ℕ):ℝ)/L ω)+2*1*(ε/8)+2*Rloss ω)
  let Hsup:=fun ω=>Cu*(1*(L ω)^(γ-1)+(Br/(1-ρb))/L ω+Reta ω/L ω)
  let Iupper:=fun ω=>2*(Cεb*(Eb+B ω)*((m+(k+1):ℕ):ℝ)/L ω+Cεb*Eb*((m+(k+1):ℕ):ℝ)/L ω*Reta ω+ε/8)
  let Wupper:=fun ω=>2*(Rloss ω+1*(ε/8))
  let Error:=fun ω=>ηprob/4+(κ*((m+(k+1):ℕ):ℝ)/L ω+Ct*(L ω)^(γ-1))/(ε/8)+
    2*(K*((1-σ)⁻¹)^s*(1+1/(γ*s/2-1)))/(1^(s/2)*(L ω)^(γ*s/2-1))
  let Entry : Set Ω:={ω | max Kprior (max Lslow L0)≤L ω ∧ D0 ω/L ω≤ζentry}
  have hL1 (ω : Ω) : 1≤L ω:=hKprior.trans (hLK ω)
  have hLp (ω : Ω) : 0<L ω:=zero_lt_one.trans_le (hL1 ω)
  have hV (ω : Ω) : 0≤V 0 ω:=
    (source_closed_coordinate_positive p q m k truth Ac Bc S W hbij (s₀ ω) (hI ω) _ _ 0).posSemidef.2 (coordinateVector (e 0 ω))
  have hLog (ω : Ω) : 0≤Real.log (H ω/L ω):=Real.log_nonneg ((le_div_iff₀ (hLp ω)).mpr (by simpa using hHL ω))
  have hD0 (ω : Ω) : 0≤D0 ω:=by dsimp only [D0,Mstar];linarith only [hV ω,sq_nonneg ‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖,hRn (L ω),hLog ω]
  have hhist (ω : Ω) : Mstar ω≤D0 ω:=by dsimp only [D0];linarith only [hV ω,hRn (L ω),hLog ω]
  have hVm : Measurable[F 0] (V 0):=@initial_coordinate_energy_measurable Ω (F 0) p q m k truth Ac Bc S W hbij s₀ hs₀
  have hMm : Measurable[F 0] Mstar:=(@euclidean_norm_measurable Ω (F 0) _ _ (@physical_history_measurable Ω (F 0) p q s₀ hs₀)).pow_const 2
  have hDm : Measurable[F 0] D0:=(((measurable_const.add hVm).add hMm).add (hRm.comp hLm)).add ((hHm.div hLm).log)
  have hEntry : MeasurableSet[F 0] Entry:=(measurableSet_le measurable_const hLm).inter (measurableSet_le (hDm.div hLm) measurable_const)
  have hBounds (ω : Ω) (hω : ω∈Entry) :
      D0 ω≤L ω ∧ Reta ω≤L ω ∧ 4*Cη*(Cεe*Ee*((m+(k+1):ℕ):ℝ))≤L ω ∧ Hsup ω≤1 ∧
      Reta ω≤ε*L ω ∧ Hsup ω≤ε ∧ Iupper ω≤ε ∧ Wupper ω≤ε*L ω ∧ Error ω≤ηprob:=by
    have hf:=hFinite (L ω) (D0 ω) (Mstar ω) ((le_max_right Lslow L0).trans ((le_max_right Kprior (max Lslow L0)).trans hω.1)) (hD0 ω) (hhist ω) hω.2
    dsimp only at hf
    have hBmatch : Bcoef*(D0 ω+1)*(L ω)^(γ-1)=B ω:=by dsimp only [Bcoef,B];ring
    have hRmatch : Rcoef*(D0 ω+1)*(L ω)^(γ-1)=Rloss ω:=by dsimp only [Rcoef,Rloss];ring
    rw [hBmatch,hRmatch] at hf
    exact hf
  obtain ⟨G,hG,hProb,hGood⟩:=hActual F s₀ r w H L hI hs₀ hr hrb hw hmean hvar hhigh hdefined hHm hLm hLK hHL hprior b
  refine ⟨G,hG,hEntry,?_,?_⟩
  · filter_upwards [hProb] with ω hp
    intro hω
    have he:=(hBounds ω hω).2.2.2.2.2.2.2.2
    change 1-Error ω≤_ at hp
    linarith only [he,hp]
  · filter_upwards [hGood] with ω hg
    intro hω hentry N hsmall hgain hcompare
    obtain ⟨hDL,hSL,hlarge,hh1,hSε,hhε,hIε,hWε,he⟩:=hBounds ω hentry
    obtain ⟨hprefix,hpoint⟩:=hg hω ((le_max_left Lslow L0).trans ((le_max_right Kprior (max Lslow L0)).trans hentry.1)) hDL hSL hlarge hh1 N hsmall hgain hcompare
    constructor
    · intro T hTN
      obtain ⟨hv,hd,hS,hI,hW⟩:=hprefix T hTN
      exact ⟨hv,hd,hS.trans hSε,hI.trans hIε,hW.trans hWε⟩
    · intro j hj
      exact ⟨(hpoint j hj).1,(hpoint j hj).2.trans hhε⟩

end GramCov.LocalEnergy
