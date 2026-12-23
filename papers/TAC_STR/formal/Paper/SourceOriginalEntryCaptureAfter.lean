import Paper.SourceOriginalEntryRatio
import Paper.SourceUniformRecordCaptureAfter
import Paper.SourceRegressorComplete
set_option autoImplicit false
set_option maxHeartbeats 28000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
  GramCov.AuxiliaryScore MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal ProbabilityTheory Classical Topology
open Paper002.Moment.BurstWindow
theorem source_original_record_entry_capture_probability_after {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    (s_init : Paper002.ClosedState p q) (hInit : s_init.1.2.PosDef) (K0 : ℝ)
    (κ s K γ : ℝ) (hκ : 0<κ) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K)
    (hγ : γ<1) (hγs : 1<γ*s/2) :
    let hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
    let ES:=strongEmbedding (a+1) (k+1)
    let P:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
    let ef : Fin (a+1)⊕Fin (k+1)≃Fin ((a+1)+(k+1)):=finSumFinEquiv
    let originalPrior:=Matrix.reindex ef.symm ef.symm (Γᵀ*s_init.1.2*Γ)
    let Fn:=sourceNoiseMatrix (a+1) Bc W
    let cn:=sourceNoiseImpulse (a+1) Bc W
    ∃cP : Fin (a+1)→ℕ→ℝ,∃Kinv Cb ρ Kprior U l c1 C1 : ℝ,∃Rslow : ℝ→ℝ,
      0≤Kinv ∧ 0≤Cb ∧ 0<ρ ∧ ρ<1 ∧
      (∀i,Summable (fun n=>|cP i n|)) ∧ (∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(P i:PowerSeries ℝ)) ∧
      1≤Kprior ∧ 0<U ∧ 0<l ∧ 0<c1 ∧ 0<C1 ∧ Measurable Rslow ∧
      (∀x,0≤Rslow x) ∧ Tendsto Rslow atTop atTop ∧ Tendsto (fun x=>Rslow x/x) atTop (nhds 0) ∧
      ∀δtarget : ℝ,0<δtarget→∃δ : ℝ,0<δ ∧ δ≤δtarget ∧
      ∃Lstar ζ : ℝ,Kprior≤Lstar ∧ 0<ζ ∧
      ∀(Mstart : ℕ)(Fglobal : Filtration ℕ mΩ)(rglobal wglobal : ℕ→Ω→ℝ),
      (∀j,Measurable[Fglobal 0] (rglobal j))→(∀j ω,|rglobal j ω|≤Y)→
      (∀j,Measurable[Fglobal (j+1)] (wglobal j))→(∀j,μ[wglobal j|Fglobal j]=ᵐ[μ]fun _=>0)→
      (∀j,μ[(fun ω=>(wglobal j ω)^2)|Fglobal j]=ᵐ[μ]fun _=>κ)→
      (∀j,Mstart≤j→positiveConditionalMoment (Fglobal j) μ (fun ω=>ENNReal.ofReal (|wglobal j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
      ∃ξ : ℕ→Ω→Vec (a+1),∃Cξ : Ω→ℝ,(∀ω,0≤Cξ ω) ∧ (∀n ω,‖WithLp.toLp 2 (ξ n ω)‖≤Cξ ω*ρ^n) ∧
      (∀n : ℕ,∀ω,∀i : Fin (a+1),
        (Γᵀ*ᵥPaper002.closedTrajectory p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω) n) (Fin.castAdd (k+1) i)=
        linearNoiseRun Fn cn (fun j (_ : Unit)=>wglobal j ω) n () i+
        preservedResponse (-(k:ℤ)) (polynomialFilter Bc (actualInputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))-
          polynomialFilter Ac (actualOutputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))) (cP i) (n:ℤ)+ξ n ω i) ∧
      ∀(Nglobal kernelDim : ℕ)(Vk : Matrix (Fin (p+(q+1))) (Fin kernelDim) ℝ),Mstart≤Nglobal→
      let ℱ:=GramCov.shiftedFiltration Fglobal Nglobal
      let s₀:=fun ω=>Paper002.closedRun p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω) Nglobal
      let r:=fun j ω=>rglobal (Nglobal+j) ω
      let w:=fun j ω=>wglobal (Nglobal+j) ω
      let H:=fun ω=>1+‖euclideanOperator (Γᵀ*(s₀ ω).1.2*Γ)‖
      (∀i : Fin (p+(q+1)-1),NormalizedMatrixLowerBound μ (residueFiltration ℱ ((2*(p+(q+1)))-(p+(q+1)-1)+i.val) (p+(q+1)-1)) ((a+1)+(k+1)+1))→
      ∀(E : Set Ω)(L : Ω→ℝ),MeasurableSet[ℱ 0] E→Measurable[ℱ 0] L→
      (∀ω∈E,Lstar≤L ω)→(∀ω∈E,L ω≤H ω)→
      let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let ee:=fun j ω=>canonicalError p q (a+1) k truth (run j ω).1.1 Ac Bc S W hbij
      let e:=fun j ω=>coordinateVector (ee j ω)
      let M0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
      let M:=fun j ω=>Γᵀ*(run j ω).1.2*Γ
      let V:=fun j ω=>e j ω ⬝ᵥ(M j ω*ᵥe j ω)
      let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
      let BB:=fun j ω=>referenceEnvelope (M0 ω) (ES*ESᵀ) (fun i=>rr i ω) (H ω) j
      let D0:=fun ω=>1+V 0 ω+‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2+Rslow (L ω)+Real.log (H ω/L ω)
      let qsig:=fun ω=>polynomialFilter Bc (actualInputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))-
        polynomialFilter Ac (actualOutputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))
      let aN:=fun ω=>actualFullExpandedState p q (a+1) k kernelDim truth Ac Bc P cP Fn cn Vk s_init
        (fun j=>rglobal j ω) (fun j=>wglobal j ω) Nglobal
      let Z:=fun ω=>originalPrior.toBlocks₁₂+∑n∈Finset.range Nglobal,Matrix.vecMulVec
        (linearNoiseRun Fn cn (fun j (_ : Unit)=>wglobal j ω) n ()+ξ n ω)
        (fun i : Fin (k+1)=>qsig ω ((n:ℤ)-(i:ℤ)))
      (∀ω∈E,∀x,L ω*coordinateSquare x≤x ⬝ᵥ(M0 ω*ᵥx))→
      (∀ω∈E,(V 0 ω+‖WithLp.toLp 2 (aN ω)‖^2+1+Real.log (1+H ω/L ω))/L ω≤ζ)→
      (∀ω∈E,‖euclideanOperator (Z ω)‖≤K0*L ω)→
      MeasurableSet {ω|∀N : ℕ,‖WithLp.toLp 2 (e N ω)‖<δ} ∧
      (∀ᵐω∂μ,ω∈E→(1/2:ℝ)≤μ[{ω|∀N : ℕ,‖WithLp.toLp 2 (e N ω)‖<δ}.indicator (fun _=>(1:ℝ))|ℱ 0] ω) := by
  classical
  dsimp only
  let hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
  obtain ⟨cP,Kinv,Cb,ρ,Kprior,U,l,c1,C1,Rslow,hKi,hCb,hρ,hρ1,hcs,hcP,hKprior,hU,hl,hc1,hC1,hRsm,hRsn,hRst,hRsratio,hCapture⟩:=
    source_uniform_global_record_capture_probability_after μ p q a k hp truth D Ac Bc hD hDdeg
      hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY
      s_init hInit K0 κ s K γ hκ hs hs4 hK hγ hγs
  refine ⟨cP,Kinv,Cb,ρ,Kprior,U,l,c1,C1,Rslow,hKi,hCb,hρ,hρ1,hcs,hcP,hKprior,hU,hl,hc1,hC1,hRsm,hRsn,hRst,hRsratio,?_⟩
  intro δtarget hδtarget
  obtain ⟨δ,hδ,hδle,Lcap,ζcap,hLcap,hζcap,hCapture⟩:=hCapture (c1/2) (by positivity) (by linarith) δtarget hδtarget
  obtain ⟨Lslow,hLslow,hRatio⟩:=GramCov.Nonexit.original_entry_ratio_supplies_comparison Rslow hRsratio ζcap hζcap
  let Lstar:=max Lcap Lslow
  let ζ:=min (1/(2*(Cb+1))) (ζcap/2)
  have hζ : 0<ζ:=lt_min (by positivity) (by positivity)
  refine ⟨δ,hδ,hδle,Lstar,ζ,hLcap.trans (le_max_left _ _),hζ,?_⟩
  intro Mstart Fglobal rg wg hr hrY hw hmean hvar hhigh
  obtain ⟨ξ,Cξ,hCξ,hξ,hrows,hCapture⟩:=hCapture Mstart Fglobal rg wg hr hrY hw hmean hvar hhigh
  refine ⟨ξ,Cξ,hCξ,hξ,hrows,?_⟩
  intro Nglobal kernelDim Vk hMN
  let ℱ:=GramCov.shiftedFiltration Fglobal Nglobal
  let s₀:=fun ω=>Paper002.closedRun p q truth s_init (fun j=>rg j ω) (fun j=>wg j ω) Nglobal
  let r:=fun j ω=>rg (Nglobal+j) ω
  let w:=fun j ω=>wg (Nglobal+j) ω
  let H:=fun ω=>1+‖euclideanOperator (Γᵀ*(s₀ ω).1.2*Γ)‖
  intro hTropp E L hE hLm hLL hHL
  let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let e:=fun j ω=>coordinateVector (canonicalError p q (a+1) k truth (run j ω).1.1 Ac Bc S W hbij)
  let M:=fun j ω=>Γᵀ*(run j ω).1.2*Γ
  let V:=fun j ω=>e j ω ⬝ᵥ(M j ω*ᵥe j ω)
  let D0:=fun ω=>1+V 0 ω+‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2+Rslow (L ω)+Real.log (H ω/L ω)
  let P:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
  let Fn:=sourceNoiseMatrix (a+1) Bc W
  let cn:=sourceNoiseImpulse (a+1) Bc W
  let aN:=fun ω=>actualFullExpandedState p q (a+1) k kernelDim truth Ac Bc P cP Fn cn Vk s_init
        (fun j=>rg j ω) (fun j=>wg j ω) Nglobal
  intro hprior hentry hZ
  have hp:=hCapture Nglobal kernelDim Vk hMN hTropp E L hE hLm
    (fun ω he=>hLcap.trans ((le_max_left Lcap Lslow).trans (hLL ω he))) hHL hprior
    (fun ω he=>(hentry ω he).trans (min_le_left _ _)) hZ
  have hSub (ω : Ω) (he : ω∈E) : ω∈{ω|ω∈E ∧ Lcap≤L ω ∧ D0 ω/L ω≤ζcap}:=by
    refine ⟨he,(le_max_left Lcap Lslow).trans (hLL ω he),?_⟩
    exact hRatio (L ω) (H ω) (V 0 ω) (‖WithLp.toLp 2 (aN ω)‖^2)
      (‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2)
      ((le_max_right Lcap Lslow).trans (hLL ω he)) (hHL ω he)
      (physical_history_le_full_expanded p q (a+1) k kernelDim truth Ac Bc P cP Fn cn Vk s_init
        (fun j=>rg j ω) (fun j=>wg j ω) Nglobal)
      ((hentry ω he).trans (min_le_right _ _))
  refine ⟨hp.2.1,?_⟩
  filter_upwards [hp.2.2] with ω hh
  intro he
  exact hh (hSub ω he)

end GramCov.RecordMeasure
