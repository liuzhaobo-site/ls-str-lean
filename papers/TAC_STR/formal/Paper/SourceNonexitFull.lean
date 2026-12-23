import Paper.SourceOriginalEntryCapture
import Paper.SourceUniformRestartPerformance
import LegacyPaper002.GenuineNoise
set_option autoImplicit false
set_option maxHeartbeats 28000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
  GramCov.AuxiliaryScore MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped BigOperators ENNReal ProbabilityTheory Classical Topology
open Paper002.Moment.BurstWindow
universe u
theorem source_original_nonexit_complete (guo : Paper002.Moment.GuoGlobal.GuoRegularizedLSBounds.{u}) {Ω : Type u} [mΩ : MeasurableSpace Ω]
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
      ∀(Fglobal : Filtration ℕ mΩ)(rglobal wglobal : ℕ→Ω→ℝ),
      (∀j,Measurable[Fglobal 0] (rglobal j))→(∀j ω,|rglobal j ω|≤Y)→
      (∀j,Measurable[Fglobal (j+1)] (wglobal j))→(∀j,μ[wglobal j|Fglobal j]=ᵐ[μ]fun _=>0)→
      (∀j,positiveConditionalMoment (Fglobal j) μ (fun ω=>ENNReal.ofReal ((wglobal j ω)^2))=ᵐ[μ]fun _=>ENNReal.ofReal κ)→
      (∀j,positiveConditionalMoment (Fglobal j) μ (fun ω=>ENNReal.ofReal (|wglobal j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
      (∀ᵐω∂μ,∀n,Paper002.closedGain p q (Paper002.closedRun p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω) n)≠0)→
      ∃ξ : ℕ→Ω→Vec (a+1),∃Cξ : Ω→ℝ,(∀ω,0≤Cξ ω) ∧ (∀n ω,‖WithLp.toLp 2 (ξ n ω)‖≤Cξ ω*ρ^n) ∧
      (∀n : ℕ,∀ω,∀i : Fin (a+1),
        (Γᵀ*ᵥPaper002.closedTrajectory p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω) n) (Fin.castAdd (k+1) i)=
        linearNoiseRun Fn cn (fun j (_ : Unit)=>wglobal j ω) n () i+
        preservedResponse (-(k:ℤ)) (polynomialFilter Bc (actualInputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))-
          polynomialFilter Ac (actualOutputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))) (cP i) (n:ℤ)+ξ n ω i) ∧
      (∀ᵐω∂μ,∀N0 : ℕ,
        let sN:=Paper002.closedRun p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω) N0
        let rN:=fun j=>rglobal (N0+j) ω
        let wN:=fun j=>wglobal (N0+j) ω
        (∀j,‖WithLp.toLp 2 (coordinateVector (canonicalError p q (a+1) k truth
          (Paper002.closedRun p q truth sN rN wN j).1.1 Ac Bc S W hbij))‖<δ)→
        ((fun N=>∑j∈Finset.range N,(Paper002.closedResidual p q truth sN rN wN j)^2)=o[atTop] (fun N=>(N:ℝ))) ∧
        (regressorEnergy (Paper002.closedTrajectory p q truth sN rN wN)=O[atTop] (fun N=>(N:ℝ)))) ∧
      ∀(Nglobal kernelDim : ℕ)(Vk : Matrix (Fin (p+(q+1))) (Fin kernelDim) ℝ),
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
  have hBfn : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0:=by
    intro z hz
    simpa only [←hmodelB,input_polynomial_ofFn] using hmin z hz
  obtain ⟨δp,hδp,hPerf⟩:=GramCov.Nonexit.source_uniform_canonical_restart_performance guo p q truth hBfn (a+1) k Ac Bc S W hbij
  obtain ⟨cP,Kinv,Cb,ρ,Kprior,U,l,c1,C1,Rslow,hKi,hCb,hρ,hρ1,hcs,hcP,hKprior,hU,hl,hc1,hC1,hRsm,hRsn,hRst,hRsratio,hCapture⟩:=
    source_original_record_entry_capture_probability μ p q a k hp truth D Ac Bc hD hDdeg
      hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY
      s_init hInit K0 κ s K γ hκ hs hs4 hK hγ hγs
  refine ⟨cP,Kinv,Cb,ρ,Kprior,U,l,c1,C1,Rslow,hKi,hCb,hρ,hρ1,hcs,hcP,hKprior,hU,hl,hc1,hC1,hRsm,hRsn,hRst,hRsratio,?_⟩
  intro δtarget hδtarget
  obtain ⟨δ,hδ,hδle,Lstar,ζ,hLstar,hζ,hCapture⟩:=hCapture (min δtarget δp) (lt_min hδtarget hδp)
  have hδP : δ≤δp:=hδle.trans (min_le_right _ _)
  refine ⟨δ,hδ,hδle.trans (min_le_left _ _),Lstar,ζ,hLstar,hζ,?_⟩
  intro Fglobal rg wg hr hrY hw hmean hvar hhigh hdefined
  have hvarp (n : ℕ) : positiveConditionalMoment (Fglobal n) μ (fun ω=>ENNReal.ofReal (wg n ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal ((Real.sqrt κ)^2):=by
    simpa only [Real.sq_sqrt hκ.le] using hvar n
  have hi (n : ℕ):=Paper002.Moment.GenuineNoise.genuine_variance_integrable μ Fglobal (wg n)
    ((hw n).mono (Fglobal.le (n+1)) le_rfl) n (Real.sqrt κ) (hvarp n)
  have hv (n : ℕ) : μ[(fun ω=>wg n ω^2)|Fglobal n]=ᵐ[μ]fun _=>κ:=by
    have hh:=positive_constant_to_condExp (Fglobal n) μ (Fglobal.le n) (fun ω=>wg n ω^2)
      (((hw n).mono (Fglobal.le (n+1)) le_rfl).pow_const 2) (hi n).2
      (ae_of_all μ (fun _=>sq_nonneg _)) κ hκ.le (hvar n)
    exact hh
  obtain ⟨ξ,Cξ,hCξ,hξ,hrows,hCapture⟩:=hCapture Fglobal rg wg hr hrY hw hmean hv hhigh
  have hHigh : ∀ᵐω∂μ,∃Q : ℝ,0≤Q ∧ ∀n,positiveConditionalMoment (Fglobal n) μ
      (fun x=>ENNReal.ofReal (|wg n x|^s)) ω≤ENNReal.ofReal Q:=by
    filter_upwards [ae_all_iff.mpr hhigh] with ω hh
    exact ⟨K,hK,hh⟩
  have hRef : ∀ᵐω∂μ,∃B : ℝ,∀n,|rg n ω|≤B:=ae_of_all μ (fun ω=>⟨Y,fun n=>hrY n ω⟩)
  have hRates:=hPerf μ Fglobal (fun _=>s_init) measurable_const rg wg hr hw (fun _=>hInit)
    (Real.sqrt κ) s (by simpa only [Real.sq_sqrt hκ.le] using hκ) hs hmean hvarp hHigh hRef hdefined
  refine ⟨ξ,Cξ,hCξ,hξ,hrows,?_,hCapture⟩
  filter_upwards [hRates] with ω hh
  intro N0 hball
  have hrates:=hh N0 (fun j=>(hball j).le.trans hδP)
  exact ⟨hrates.1,hrates.2.1⟩

end GramCov.RecordMeasure
