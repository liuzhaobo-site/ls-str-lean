import Paper.SourceZeroClockNonexit
import Paper.SourceTransientEnvelope
set_option autoImplicit false
set_option maxHeartbeats 28000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
  GramCov.AuxiliaryScore GramCov.GlobalActual MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal ProbabilityTheory Classical Topology
open Paper002.Moment.BurstWindow
-- main.tex:350-365,516-522,1041-1055. The true auxiliary transient is exactly the original initial-history transient, with one deterministic geometric envelope.
theorem source_zero_clock_true_transient_capture_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W) (aBound b : ℕ)
    (s_init : Paper002.ClosedState p q) (hInit : s_init.1.2.PosDef) (K0 : ℝ)
    (σ s γ : ℝ) (hσ : 0<σ^2) (hs : 2<s) (hs4 : s≤4)
    (hγ : γ<1) (hγs : 1<γ*s/2) :
    letI : IsProbabilityMeasure (signPathMeasure σ):=sign_path_probability σ
    let μc:=μ.prod (signPathMeasure σ)
    let hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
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
      ∀(Fbase : Filtration ℕ mΩ)(rbase wbase : ℕ→Ω→ℝ),
      (∀j,Measurable[Fbase 0] (rbase j))→
      (∀j,Measurable[Fbase (j+1)] (wbase j))→
      (∀j,μ[wbase j|Fbase j]=ᵐ[μ]fun _=>0)→
      (∀j,positiveConditionalMoment (Fbase j) μ (fun ω=>ENNReal.ofReal (wbase j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))→
      let Fglobal:=productFiltration Fbase signFiltration
      let rglobal:=fun j (z : Ω×(ℕ→ℝ))=>boundedReference (aBound:ℝ) (rbase j) z.1
      let wglobal:=continuedNoise μ Fbase wbase s 0 (ENNReal.ofReal (b:ℝ))
      ∃ξ : ℕ→(Ω×(ℕ→ℝ))→Vec (a+1),∃Cξ : ℝ,0≤Cξ ∧ (∀n ω,‖WithLp.toLp 2 (ξ n ω)‖≤Cξ*ρ^n) ∧
      (∀n ω,ξ n ω=GramCov.InitialTransient.actualTransientRow p q (a+1) k truth Ac Bc S W cP s_init 0 0 n) ∧
      (∀n : ℕ,∀ω,∀i : Fin (a+1),
        (Γᵀ*ᵥPaper002.closedTrajectory p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω) n) (Fin.castAdd (k+1) i)=
        linearNoiseRun Fn cn (fun j (_ : Unit)=>wglobal j ω) n () i+
        preservedResponse (-(k:ℤ)) (polynomialFilter Bc (actualInputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))-
          polynomialFilter Ac (actualOutputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))) (cP i) (n:ℤ)+ξ n ω i) ∧
      ∀(Nglobal kernelDim : ℕ)(Vk : Matrix (Fin (p+(q+1))) (Fin kernelDim) ℝ),
      let ℱ:=GramCov.shiftedFiltration Fglobal Nglobal
      let s₀:=fun ω=>Paper002.closedRun p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω) Nglobal
      let r:=fun j ω=>rglobal (Nglobal+j) ω
      let w:=fun j ω=>wglobal (Nglobal+j) ω
      let H:=fun ω=>1+‖euclideanOperator (Γᵀ*(s₀ ω).1.2*Γ)‖
      (∀i : Fin (p+(q+1)-1),NormalizedMatrixLowerBound μc (residueFiltration ℱ ((2*(p+(q+1)))-(p+(q+1)-1)+i.val) (p+(q+1)-1)) ((a+1)+(k+1)+1))→
      ∀(E : Set (Ω×(ℕ→ℝ)))(L : (Ω×(ℕ→ℝ))→ℝ),MeasurableSet[ℱ 0] E→Measurable[ℱ 0] L→
      (∀ω∈E,Lstar≤L ω)→(∀ω∈E,L ω≤H ω)→
      let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let ee:=fun j ω=>canonicalError p q (a+1) k truth (run j ω).1.1 Ac Bc S W hbij
      let e:=fun j ω=>coordinateVector (ee j ω)
      let M0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
      let M:=fun j ω=>Γᵀ*(run j ω).1.2*Γ
      let V:=fun j ω=>e j ω ⬝ᵥ(M j ω*ᵥe j ω)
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
      (∀ᵐω∂μc,ω∈E→(1/2:ℝ)≤μc[{ω|∀N : ℕ,‖WithLp.toLp 2 (e N ω)‖<δ}.indicator (fun _=>(1:ℝ))|ℱ 0] ω) := by
  classical
  dsimp only
  letI : IsProbabilityMeasure (signPathMeasure σ):=sign_path_probability σ
  let μc:=μ.prod (signPathMeasure σ)
  have hminFull : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z (D*Bc)≠0 := by
    intro z hz
    simpa only [Polynomial.aeval_def,Polynomial.eval_map] using hmin z hz
  have hminBc:=(factored_minimum_phase (D*Bc) D Bc rfl hminFull).2
  obtain ⟨cP,Kinv,Cb,ρ,Kprior,U,l,c1,C1,Rslow,hKi,hCb,hρ,hρ1,hcs,hcP,hKprior,hU,hl,hc1,hC1,hRsm,hRsn,hRst,hRsratio,hCapture⟩:=
    source_zero_clock_original_record_capture_probability μ p q a k hp truth D Ac Bc hD hDdeg
      hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW aBound b
      s_init hInit K0 σ s γ hσ hs hs4 hγ hγs
  refine ⟨cP,Kinv,Cb,ρ,Kprior,U,l,c1,C1,Rslow,hKi,hCb,hρ,hρ1,hcs,hcP,hKprior,hU,hl,hc1,hC1,hRsm,hRsn,hRst,hRsratio,?_⟩
  intro δtarget hδtarget
  obtain ⟨δ,hδ,hδle,Lstar,ζ,hLstar,hζ,hCapture⟩:=hCapture δtarget hδtarget
  refine ⟨δ,hδ,hδle,Lstar,ζ,hLstar,hζ,?_⟩
  intro Fbase rb wb hr hw hmean hvar
  obtain ⟨ξ,Cξ,hCξ,hξ,hrows,hcap⟩:=hCapture Fbase rb wb hr hw hmean hvar
  let rc:=fun j (z : Ω×(ℕ→ℝ))=>boundedReference (aBound:ℝ) (rb j) z.1
  let wc:=continuedNoise μ Fbase wb s 0 (ENNReal.ofReal (b:ℝ))
  obtain ⟨C,hC,hχ,hdet,hall⟩:=GramCov.InitialTransient.source_actual_transient_uniform_envelope.{_,0}
    p q a k truth D Ac Bc hp hmodelA hmodelB hminBc hAc hA hB hsize S hS W hW cP hcP
    s_init μc rc wc ξ ρ Cξ hCξ hξ (fun ω n i=>hrows n ω i)
  refine ⟨ξ,C,hC,?_,hdet,hrows,hcap⟩
  intro n ω
  rw [hdet n ω]
  exact hχ n
end GramCov.RecordMeasure
