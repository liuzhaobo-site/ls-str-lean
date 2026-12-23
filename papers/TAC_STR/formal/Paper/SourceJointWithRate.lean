import Paper.SourceAllLocalBounds
import Paper.LocalJointData
import Paper.SourceSlowStoppedLS
import Paper.SourceUniformStoppedThreshold

set_option autoImplicit false
set_option maxHeartbeats 8000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking GramCov.GrowthState Paper002.Moment.BurstWindow
open scoped BigOperators ENNReal ProbabilityTheory
namespace GramCov.LocalEnergy

theorem source_local_energy_joint_with_rate {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) (Y : ℝ) (hY : 0≤Y) (κ s K γ Aenv ρextra : ℝ)
    (hκ : 0<κ) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hγ : γ<1) (hγs : 1<γ*s/2)
    (hAe : 0<Aenv) (hρextra : 0≤ρextra) (hρextra1 : ρextra<1) :
    let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    ∃Kprior C Cd : ℝ,∃Rslow : ℝ→ℝ,1≤Kprior ∧ 0≤C ∧ 0≤Cd ∧ Measurable Rslow ∧
      (∀x,0≤Rslow x) ∧ Filter.Tendsto Rslow Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun x=>Rslow x/x) Filter.atTop (nhds 0) ∧
      ∀c : ℝ,0<c→∃δ δtest Cη Cεe Ee Cεb Eb ρe ρb σ Cn Cr Br Ct : ℝ,
        0<δ ∧ 0<δtest ∧ δ≤δtest ∧ 0≤Cη ∧ 0≤Cεe ∧ 0≤Ee ∧ 0≤Cεb ∧ 0≤Eb ∧
        0<ρe ∧ ρe<1 ∧ 0<ρb ∧ ρb<1 ∧ 0<σ ∧ σ<1 ∧ ρextra≤σ ∧ 0≤Cn ∧ 0≤Cr ∧ 0≤Br ∧ 0≤Ct ∧
      ∀ν ηprob : ℝ,0<ν→0<ηprob→∃Lslow : ℝ,
      ∀(F : Filtration ℕ mΩ) (s₀ : Ω→Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ) (H L : Ω→ℝ),
      (∀ω,(s₀ ω).1.2.PosDef)→Measurable[F 0] s₀→
      (∀j,Measurable[F 0] (r j))→(∀j ω,|r j ω|≤Y)→
      (∀j,Measurable[F (j+1)] (w j))→(∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)→
      (∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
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
      let B:=fun ω=>((C/c)*Aenv*(D0 ω+1)*(1+1/(1-γ)))*(L ω)^(γ-1)
      let Rloss:=fun ω=>((c+C)/c^2)*Aenv*C*(D0 ω+1)*(1+1/((1-γ)/2))*
        (1+(2:ℝ)^((1-γ)/2)*(1-γ)*(1+1/((1-γ)-(1-γ)/2)))*(L ω)^(γ-1)
      let Reta:=fun ω=>2*Cη*(Mstar ω+2*ν+2*(Cεe*(Ee+B ω)*((m+(k+1):ℕ):ℝ)/L ω)+2*Aenv*ν+2*Rloss ω)
      let Hsup:=fun ω=>(3*(2*((c+C)/c^2)*Cn+c⁻¹*Cr^2/(1-ρb)+c⁻¹))*
        (Aenv*(L ω)^(γ-1)+(Br/(1-ρb))/L ω+Reta ω/L ω)
      let Iupper:=fun ω=>2*(Cεb*(Eb+B ω)*((m+(k+1):ℕ):ℝ)/L ω+Cεb*Eb*((m+(k+1):ℕ):ℝ)/L ω*Reta ω+ν)
      let Wupper:=fun ω=>2*(Rloss ω+Aenv*ν)
      (∀ω x,L ω*coordinateSquare x≤x ⬝ᵥ(A0 ω*ᵥx))→∀b : ℕ,
      ∃G : Set Ω,MeasurableSet G ∧
        ((fun ω=>1-(ηprob+(κ*((m+(k+1):ℕ):ℝ)/L ω+Ct*(L ω)^(γ-1))/ν+
          2*(K*((1-σ)⁻¹)^s*(1+1/(γ*s/2-1)))/(Aenv^(s/2)*(L ω)^(γ*s/2-1))))≤ᵐ[μ]
          μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
        ∀ᵐω∂μ,ω∈G→Lslow≤L ω→D0 ω≤L ω→Reta ω≤L ω→4*Cη*(Cεe*Ee*((m+(k+1):ℕ):ℝ))≤L ω→Hsup ω≤1→∀N : ℕ,
          (∀j<N,‖e j ω‖≤δ)→(∀j<N,Paper002.closedGain p q (run j ω)≠0)→
          (∀j<N,∀x : Vec (m+(k+1)),c*(x ⬝ᵥ(referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))→
          (∀T≤N,V T ω+(∑j∈Finset.range T,(eps j ω)^2)≤2*C*(D0 ω+Real.log (1+(T:ℝ)/H ω)) ∧
            (∑j∈Finset.range T,coordinateSquare (drow j ω))≤Cd*(1+2*C)*(D0 ω+Real.log (1+(T:ℝ)/H ω)) ∧
            (∑j∈Finset.range T,coordinateSquare (eta j ω))≤Reta ω ∧
            (∑j∈Finset.range (T-1),coordinateSquare (coordinateVector (e (j+1) ω-e j ω)))≤Iupper ω ∧
            (∑j∈Finset.range (T-1),coordinateSquare (coordinateScaling (e j ω)*ᵥcoordinateVector (e (j+1) ω-e j ω))*(noiseEnvelope σ w (j+b) ω)^2)≤Wupper ω) ∧
          (∀j<N,‖(e j ω).1‖^2≤C*(D0 ω+Real.log (1+(j:ℝ)/H ω))/(c*(L ω+(j:ℝ))) ∧ hh j ω≤Hsup ω) := by
  classical
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  have hBfn : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0:=by
    intro z hz
    have hb:=hmin z hz
    rw [←hmodelB,input_polynomial_ofFn] at hb
    exact hb
  obtain ⟨Kprior,δLS,C,Rslow,hKprior,hδLS,hC,hRm,hRn,hRt,hRratio,hLSUniform⟩:=source_coordinate_weighted_slow_stopped_probability μ p q m k truth Ac Bc S W hbij hBfn
    Y κ s K hκ hs hs4 hK
  obtain ⟨δb,Cεb,Eb,ρb,Cn,Cr,Br,Cd,hδb,hCεb,hEb,hρb,hρb1,hCn,hCr,hBr,hCd,hAll⟩:=source_all_local_bounds p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY
  refine ⟨Kprior,C,Cd,Rslow,hKprior,hC,hCd,hRm,hRn,hRt,hRratio,?_⟩
  intro c hc
  obtain ⟨δe,δtest,Cη,Cεe,Ee,ρe,Ct,hδe,hδtest,hδetest,hCη,hCεe,hEe,hρe,hρe1,hCt,hEnergy⟩:=
    source_stopped_tracking_uniform_threshold_probability p q m k truth D Ac Bc
      hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY γ κ c C C Aenv hγ hκ hc hC hC hAe.le
  let δ:=min δLS (min δb δe)
  let σ:=max ρextra (max ρb ρe)
  have hρbσ : ρb≤σ:=(le_max_left ρb ρe).trans (le_max_right ρextra (max ρb ρe))
  have hρeσ : ρe≤σ:=(le_max_right ρb ρe).trans (le_max_right ρextra (max ρb ρe))
  have hδ : 0<δ:=lt_min hδLS (lt_min hδb hδe)
  have hδtest' : δ≤δtest:=(min_le_right δLS (min δb δe)).trans ((min_le_right δb δe).trans hδetest)
  have hσ : 0<σ:=hρb.trans_le hρbσ
  have hσ1 : σ<1:=max_lt hρextra1 (max_lt hρb1 hρe1)
  refine ⟨δ,δtest,Cη,Cεe,Ee,Cεb,Eb,ρe,ρb,σ,Cn,Cr,Br,Ct,hδ,hδtest,hδtest',hCη,hCεe,hEe,hCεb,hEb,hρe,hρe1,hρb,hρb1,hσ,hσ1,le_max_left _ _,hCn,hCr,hBr,hCt,?_⟩
  intro ν ηprob hν hη
  obtain ⟨Lslow,hLS⟩:=hLSUniform ηprob hη
  refine ⟨Lslow,?_⟩
  intro F s₀ r w H L hI hs₀ hr hrb hw hmean hvar hhigh hHm hLm hLK hHL hprior b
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
  let Mstar:=fun ω=>‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2
  let D0:=fun ω=>1+V 0 ω+Mstar ω+Rslow (L ω)+Real.log (H ω/L ω)
  let Dcap:=fun ω=>min (D0 ω) (L ω)
  let B:=fun ω=>((C/c)*Aenv*(D0 ω+1)*(1+1/(1-γ)))*(L ω)^(γ-1)
  let Rloss:=fun ω=>((c+C)/c^2)*Aenv*C*(D0 ω+1)*(1+1/((1-γ)/2))*
    (1+(2:ℝ)^((1-γ)/2)*(1-γ)*(1+1/((1-γ)-(1-γ)/2)))*(L ω)^(γ-1)
  let Reta:=fun ω=>2*Cη*(Mstar ω+2*ν+2*(Cεe*(Ee+B ω)*((m+(k+1):ℕ):ℝ)/L ω)+2*Aenv*ν+2*Rloss ω)
  have hL1 (ω : Ω) : 1≤L ω:=hKprior.trans (hLK ω)
  have hLp (ω : Ω) : 0<L ω:=zero_lt_one.trans_le (hL1 ω)
  have hHp (ω : Ω) : 0<H ω:=(hLp ω).trans_le (hHL ω)
  have hV (j : ℕ) (ω : Ω) : 0≤V j ω:=by
    exact (source_closed_coordinate_positive p q m k truth Ac Bc S W hbij (s₀ ω) (hI ω) _ _ j).posSemidef.2 (coordinateVector (e j ω))
  have hLog (ω : Ω) : 0≤Real.log (H ω/L ω):=Real.log_nonneg ((le_div_iff₀ (hLp ω)).mpr (by simpa using hHL ω))
  have hD0 (ω : Ω) : 0≤D0 ω:=by dsimp only [D0,Mstar];linarith only [hV 0 ω,sq_nonneg ‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖,hRn (L ω),hLog ω]
  have hhist (ω : Ω) : Mstar ω≤D0 ω:=by dsimp only [D0];linarith only [hV 0 ω,hRn (L ω),hLog ω]
  have hVm : Measurable[F 0] (V 0):=@initial_coordinate_energy_measurable Ω (F 0) p q m k truth Ac Bc S W hbij s₀ hs₀
  have hMm : Measurable[F 0] Mstar:=(@euclidean_norm_measurable Ω (F 0) _ _ (@physical_history_measurable Ω (F 0) p q s₀ hs₀)).pow_const 2
  have hDm : Measurable[F 0] D0:=(((measurable_const.add hVm).add hMm).add (hRm.comp hLm)).add ((hHm.div hLm).log)
  have hDcm : Measurable[F 0] Dcap:=hDm.min hLm
  obtain ⟨GLS,hGL,hPL,hLSbound⟩:=hLS F s₀ r w hI hs₀ hr hrb hw hmean hvar hhigh
  obtain ⟨GE,hGE,hPE,hNoisePrefix,hSum,hTrack⟩:=hEnergy ν hν μ F s₀ r w H L Dcap hs₀ hI hr hrb hw hvar hHm hLm hDcm hL1 hHL
    (fun ω=>le_min (hD0 ω) (zero_le_one.trans (hL1 ω))) (fun ω=>min_le_right _ _) hprior
  obtain ⟨G0,hG0,hP0,hEnv0⟩:=source_noise_envelope_good_event μ F σ s γ K Aenv hσ.le hσ1 hs hγs hK hAe 0 w hw hhigh L hLm hL1
  obtain ⟨Gb,hGb,hPb,hEnvb⟩:=source_noise_envelope_good_event μ F σ s γ K Aenv hσ.le hσ1 hs hγs hK hAe b w hw hhigh L hLm hL1
  let en:=fun ω=>(κ*((m+(k+1):ℕ):ℝ)/L ω+Ct*(L ω)^(γ-1))/ν
  let ev:=fun ω=>(K*((1-σ)⁻¹)^s*(1+1/(γ*s/2-1)))/(Aenv^(s/2)*(L ω)^(γ*s/2-1))
  have hPLE:=conditional_intersection_variable_lower μ (F 0) (F.le 0) GLS GE hGL hGE (fun _=>ηprob) en hPL hPE
  have hP0b:=conditional_intersection_variable_lower μ (F 0) (F.le 0) G0 Gb hG0 hGb ev ev hP0 hPb
  have hPall:=conditional_intersection_variable_lower μ (F 0) (F.le 0) (GLS∩GE) (G0∩Gb) (hGL.inter hGE) (hG0.inter hGb)
    (fun ω=>ηprob+en ω) (fun ω=>ev ω+ev ω) hPLE hP0b
  refine ⟨(GLS∩GE)∩(G0∩Gb),(hGL.inter hGE).inter (hG0.inter hGb),?_,?_⟩
  · simpa only [en,ev,div_add_div_same,show (2:ℝ)*_=_+_ from two_mul _] using hPall
  · filter_upwards [hSum,hTrack] with ω hsums htrack
    intro hω hLslow hDL hRetaL hlarge hHsup N hsmall hgain hcompare
    have hcap : Dcap ω=D0 ω:=min_eq_left hDL
    have hsmallLS (j : ℕ) (hj : j<N) : ‖e j ω‖≤δLS:=(hsmall j hj).trans (min_le_left _ _)
    have hsmallE (j : ℕ) (hj : j<N) : ‖e j ω‖≤δe:=(hsmall j hj).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsmallAll (j : ℕ) (hj : j<N) : ‖e j ω‖≤min δb δtest:=le_min
      ((hsmall j hj).trans ((min_le_right _ _).trans (min_le_left _ _))) ((hsmall j hj).trans hδtest')
    have hweighted (T : ℕ) (hTN : T≤N) : V T ω+(∑j∈Finset.range T,(eps j ω)^2/(1+hh j ω))≤
        C*(D0 ω+Real.log (1+(T:ℝ)/H ω)):=hLSbound ω hω.1.1 (L ω) (H ω) T (hLK ω) hLslow (hHL ω) (hprior ω)
      (fun j hj=>hgain j (by omega)) (fun j hj=>hsmallLS j (by omega))
    have hhpos (j : ℕ) : 0≤hh j ω:=Paper002.leverage_nonnegative _ _
      (Paper002.information_positive_all (A0 ω) (fun i=>φ i ω)
        (rectangular_congruence_positive Γ (s₀ ω).1.2 (hI ω) (source_coordinate_bijective p q m k Ac Bc S W hbij).1) j)
    have henergy (j : ℕ) (hj : j<N) : V j ω≤C*(Dcap ω+Real.log (1+(j:ℝ)/H ω)):=by
      rw [hcap]
      have hne : 0≤∑i∈Finset.range j,(eps i ω)^2/(1+hh i ω):=Finset.sum_nonneg (fun i hi=>div_nonneg (sq_nonneg _) (by linarith [hhpos i]))
      linarith only [hweighted j (by omega),hne]
    have hloss (j : ℕ) (hj : j≤N-1) : (∑i∈Finset.range j,(eps i ω)^2/(1+hh i ω))≤C*(Dcap ω+Real.log (1+(j:ℝ)/H ω)):=by
      rw [hcap]
      linarith only [hweighted j (by omega),hV j ω]
    have henvE (j : ℕ) (hj : j<N) : (noiseEnvelope ρe w j ω)^2≤Aenv*(L ω+(j:ℝ))^γ:=by
      have hh:=finite_noise_envelope_square_monotone ρe σ hρe.le hρeσ (fun i=>w i ω) j
      exact hh.trans (by simpa only [Nat.add_zero] using hEnv0 ω hω.2.1 j)
    have hS : (∑j∈Finset.range N,coordinateSquare (eta j ω))≤Reta ω:=by
      have ht:=htrack hω.1.2 N hsmallE hgain henergy hcompare henvE hloss
        (by simpa only [hcap] using hRetaL) hlarge N le_rfl
      simpa only [hcap] using ht
    let keepU:=sourceAdmissible (fun j (_ : Unit)=>e j ω) (fun j _=>Paper002.closedGain p q (run j ω))
      (fun j _=>referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j) (fun j _=>M j ω)
      (fun _=>D0 ω) (fun _=>H ω) δtest c C
    let fWU:=fun j=>retainedGainWeight (fun (_ : Unit)=>L ω) γ
      (fun j _=>coordinateSquare (eta j ω))
      (fun j _=>coordinateSquare (coordinateScaling (e j ω)*ᵥactualGain (A0 ω) (fun i=>φ i ω) j)) keepU j ()*(w j ω)^2
    have hsWU : Summable fWU:=by simpa only [fWU,keepU,retainedGainWeight,sourceAdmissible,hcap] using hsums.2
    have hWprefix (Nu : ℕ) : (∑j∈Finset.range Nu,fWU j)≤ν:=by
      simpa only [fWU,keepU,retainedGainWeight,sourceAdmissible,hcap] using (hNoisePrefix ω hω.1.2 Nu).2
    have hWtotal : (∑'j,fWU j)≤ν:=hsWU.tsum_le_of_sum_range_le hWprefix
    exact hAll (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) N b (L ω) (H ω) (D0 ω) C c Aenv γ ν δtest σ (Reta ω)
      (hI ω) (hL1 ω) (hHL ω) (hD0 ω) hDL hC hc hAe.le hγ hρbσ (hhist ω)
      (fun j=>hrb j ω) (hprior ω) hsmallAll hgain hcompare hweighted
      (fun j hj=>by simpa only [Nat.add_zero] using hEnv0 ω hω.2.1 j) (fun j hj=>hEnvb ω hω.2.2 j)
      hS hRetaL (fun Nu=>(hNoisePrefix ω hω.1.2 Nu).1) hsWU hWtotal hHsup

end GramCov.LocalEnergy
