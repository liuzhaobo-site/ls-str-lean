import Paper.SourceOriginalWithRate
import Paper.SourceEntryData
set_option autoImplicit false
set_option maxHeartbeats 12000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking GramCov.GrowthState Paper002.Moment.BurstWindow
open scoped BigOperators ENNReal ProbabilityTheory Classical
namespace GramCov.LocalEnergy

theorem source_local_energy_on_initial_event_with_rate {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) (Y : ℝ) (hY : 0≤Y) (κ s K γ ρextra : ℝ)
    (hκ : 0<κ) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hγ : γ<1) (hγs : 1<γ*s/2) (hρextra : 0≤ρextra) (hρextra1 : ρextra<1)
     :
    let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    ∃Kprior C Cd : ℝ,∃Rslow : ℝ→ℝ,1≤Kprior ∧ 0≤C ∧ 0≤Cd ∧ Measurable Rslow ∧
      (∀x,0≤Rslow x) ∧ Filter.Tendsto Rslow Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun x=>Rslow x/x) Filter.atTop (nhds 0) ∧
      ∀c : ℝ,0<c→∃δ σ : ℝ,0<δ ∧ 0<σ ∧ σ<1 ∧ ρextra≤σ ∧
        ∀ε ηprob : ℝ,0<ε→0<ηprob→∃Lstar ζentry : ℝ,Kprior≤Lstar ∧ 0<ζentry ∧
      ∀(F : Filtration ℕ mΩ) (E : Set Ω) (s₀ : Ω→Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ) (H L : Ω→ℝ),
      MeasurableSet[F 0] E→(∀ω∈E,(s₀ ω).1.2.PosDef)→Measurable[F 0] s₀→
      (∀j,Measurable[F 0] (r j))→(∀j ω,ω∈E→|r j ω|≤Y)→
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
      (∀ω∈E,∀x,L ω*coordinateSquare x≤x ⬝ᵥ(A0 ω*ᵥx))→∀b : ℕ,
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
  obtain ⟨Kprior,C,Cd,Rslow,hKprior,hC,hCd,hRm,hRn,hRt,hRratio,hWhole⟩:=source_original_local_energy_with_rate μ p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY κ s K γ ρextra hκ hs hs4 hK hγ hγs hρextra hρextra1
  refine ⟨Kprior,C,Cd,Rslow,hKprior,hC,hCd,hRm,hRn,hRt,hRratio,?_⟩
  intro c hc
  obtain ⟨δ,σ,hδ,hσ,hσ1,hσextra,hAccuracy⟩:=hWhole c hc
  refine ⟨δ,σ,hδ,hσ,hσ1,hσextra,?_⟩
  intro ε ηprob hε hη
  obtain ⟨Lstar,ζentry,hLstar,hζ,hActual⟩:=hAccuracy ε ηprob hε hη
  refine ⟨Lstar,ζentry,hLstar,hζ,?_⟩
  intro F E s₀ r w H L hE hI hs₀ hr hrb hw hmean hvar hhigh hHm hLm hLK hHL hprior b
  obtain ⟨dummy,hspm,hrpm,hHpm,hLpm,hspI,hrpb,hLpK,hLpHp,hPprior,hAgree⟩:=
    GramCov.Nonexit.source_entry_patch_data F p q m k truth Ac Bc S W hbij Kprior Y hKprior hY E hE s₀ r H L
      hs₀ hr hHm hLm hI hrb hLK hHL hprior
  let sp:=E.piecewise s₀ (fun _=>dummy)
  let rp:=fun j=>E.piecewise (r j) (fun _=>0)
  let Hp:=E.piecewise H (fun _=>Kprior)
  let Lp:=E.piecewise L (fun _=>Kprior)
  obtain ⟨G,hG,hPatchedEntry,hProb,hGood⟩:=hActual F sp rp w Hp Lp hspI hspm hrpm hrpb hw hmean hvar hhigh
    hHpm hLpm hLpK hLpHp hPprior b
  let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let e:=fun j ω=>canonicalError p q m k truth (run j ω).1.1 Ac Bc S W hbij
  let M:=fun j ω=>Γᵀ*(run j ω).1.2*Γ
  let V:=fun j ω=>coordinateVector (e j ω) ⬝ᵥ(M j ω*ᵥcoordinateVector (e j ω))
  let Mstar:=fun ω=>‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2
  let D0:=fun ω=>1+V 0 ω+Mstar ω+Rslow (L ω)+Real.log (H ω/L ω)
  let Entry : Set Ω:={ω | ω∈E ∧ Lstar≤L ω ∧ D0 ω/L ω≤ζentry}
  have hVm : Measurable[F 0] (V 0):=@initial_coordinate_energy_measurable Ω (F 0) p q m k truth Ac Bc S W hbij s₀ hs₀
  have hMm : Measurable[F 0] Mstar:=(@euclidean_norm_measurable Ω (F 0) _ _ (@physical_history_measurable Ω (F 0) p q s₀ hs₀)).pow_const 2
  have hDm : Measurable[F 0] D0:=(((measurable_const.add hVm).add hMm).add (hRm.comp hLm)).add ((hHm.div hLm).log)
  have hEntry : MeasurableSet[F 0] Entry:=hE.inter ((measurableSet_le measurable_const hLm).inter (measurableSet_le (hDm.div hLm) measurable_const))
  refine ⟨G,hG,hEntry,?_,?_⟩
  · filter_upwards [hProb] with ω hp
    intro hentry
    obtain ⟨hsp,hrp,hHp,hLp⟩:=hAgree ω hentry.1
    have hsagree : sp ω=s₀ ω:=hsp
    have hragree (j : ℕ) : rp j ω=r j ω:=hrp j
    have hHagree : Hp ω=H ω:=hHp
    have hLagree : Lp ω=L ω:=hLp
    have href : (fun i=>rp i ω)=(fun i=>r i ω):=funext hragree
    apply hp
    simpa only [hsagree,href,hHagree,hLagree] using hentry.2
  · filter_upwards [hGood] with ω hg
    intro hω hentry
    obtain ⟨hsp,hrp,hHp,hLp⟩:=hAgree ω hentry.1
    have hsagree : sp ω=s₀ ω:=hsp
    have hragree (j : ℕ) : rp j ω=r j ω:=hrp j
    have hHagree : Hp ω=H ω:=hHp
    have hLagree : Lp ω=L ω:=hLp
    have href : (fun i=>rp i ω)=(fun i=>r i ω):=funext hragree
    have hpentry : Lstar≤Lp ω ∧
        (1+(coordinateVector (canonicalError p q m k truth (sp ω).1.1 Ac Bc S W hbij) ⬝ᵥ
          ((Γᵀ*(sp ω).1.2*Γ)*ᵥcoordinateVector (canonicalError p q m k truth (sp ω).1.1 Ac Bc S W hbij)))+
          ‖WithLp.toLp 2 (physicalHistory p q (sp ω))‖^2+Rslow (Lp ω)+Real.log (Hp ω/Lp ω))/Lp ω≤ζentry:=by
      simpa only [hsagree,hHagree,hLagree] using hentry.2
    have ht:=hg hω hpentry
    simpa only [hsagree,href,hHagree,hLagree,hragree] using ht

end GramCov.LocalEnergy
