import Paper.SourceZeroClockTrueTransientCapture
import Paper.SourceTerminalEntryBridge
set_option autoImplicit false
set_option maxHeartbeats 28000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
  GramCov.AuxiliaryScore GramCov.GlobalActual MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal ProbabilityTheory Classical Topology
open Paper002.Moment.BurstWindow
-- main.tex:350-365,1034-1055. The actual terminal Entry slice implies the actual global tail capture probability, without accepting that probability as a premise.
theorem source_terminal_actual_capture_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    (s_init : Paper002.ClosedState p q) (hInit : s_init.1.2.PosDef)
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
      ∀(Vk : Matrix (Fin (p+(q+1))) (Fin ((a+1)+(k+1))) ℝ)(n j : ℕ)(L : (Ω×(ℕ→ℝ))→ℝ),
      Measurable[Fglobal (n+(p+(q+1)))] L→
      (∀i : Fin (p+(q+1)-1),NormalizedMatrixLowerBound μc (residueFiltration
        (GramCov.shiftedFiltration Fglobal (n+(p+(q+1))+j))
        ((2*(p+(q+1)))-(p+(q+1)-1)+i.val) (p+(q+1)-1)) ((a+1)+(k+1)+1))→
      let Entry:={ω | sourceTerminalData p q (a+1) k truth Γ Ac Bc P cP Fn cn Vk
        s_init rglobal wglobal ξ originalPrior.toBlocks₁₂ L Lstar ζ n j ω}
      let C:={ω | ∀l : ℕ,‖WithLp.toLp 2 (coordinateVector (canonicalError p q (a+1) k truth
        (Paper002.closedRun p q truth s_init (fun t=>rglobal t ω) (fun t=>wglobal t ω)
          (n+(p+(q+1))+j+l)).1.1 Ac Bc S W hbij))‖<δ}
      MeasurableSet C ∧
      (∀ᵐω∂μc,ω∈Entry→(1/2:ℝ)≤μc[C.indicator (fun _=>(1:ℝ))|Fglobal (n+(p+(q+1))+j)] ω) := by
  classical
  dsimp only
  letI : IsProbabilityMeasure (signPathMeasure σ):=sign_path_probability σ
  let μc:=μ.prod (signPathMeasure σ)
  obtain ⟨cP,Kinv,Cb,ρ,Kprior,U,l,c1,C1,Rslow,hKi,hCb,hρ,hρ1,hcs,hcP,hKprior,hU,hl,hc1,hC1,hRsm,hRsn,hRst,hRsratio,hCapture⟩:=
    source_zero_clock_true_transient_capture_probability μ p q a k hp truth D Ac Bc hD hDdeg
      hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW aBound b
      s_init hInit 1 σ s γ hσ hs hs4 hγ hγs
  refine ⟨cP,Kinv,Cb,ρ,Kprior,U,l,c1,C1,Rslow,hKi,hCb,hρ,hρ1,hcs,hcP,hKprior,hU,hl,hc1,hC1,hRsm,hRsn,hRst,hRsratio,?_⟩
  intro δtarget hδtarget
  obtain ⟨δ,hδ,hδle,Lstar,ζ,hLstar,hζ,hCapture⟩:=hCapture δtarget hδtarget
  refine ⟨δ,hδ,hδle,Lstar,ζ,hLstar,hζ,?_⟩
  intro Fbase rb wb hr hw hmean hvar
  obtain ⟨ξ,Cξ,hCξ,hgeom,hdet,hrows,hCapture⟩:=hCapture Fbase rb wb hr hw hmean hvar
  refine ⟨ξ,Cξ,hCξ,hgeom,hdet,hrows,?_⟩
  intro Vk n j L hL hTropp
  let Fglobal:=productFiltration Fbase signFiltration
  let rg:=fun t (z : Ω×(ℕ→ℝ))=>boundedReference (aBound:ℝ) (rb t) z.1
  let wg:=continuedNoise μ Fbase wb s 0 (ENNReal.ofReal (b:ℝ))
  let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
  let P:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
  let ef : Fin (a+1)⊕Fin (k+1)≃Fin ((a+1)+(k+1)):=finSumFinEquiv
  let Zprior:=(Matrix.reindex ef.symm ef.symm (Γᵀ*s_init.1.2*Γ)).toBlocks₁₂
  let Fn:=sourceNoiseMatrix (a+1) Bc W
  let cn:=sourceNoiseImpulse (a+1) Bc W
  let N:=n+(p+(q+1))+j
  let E:={ω | sourceTerminalData p q (a+1) k truth Γ Ac Bc P cP Fn cn Vk s_init rg wg ξ Zprior L Lstar ζ n j ω}
  let hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  have hData:=source_zero_clock_bounded_continued_data μ Fbase rb wb hr hw σ s hσ hmean hvar aBound b
  have hξm (t : ℕ) : Measurable[Fglobal t] (ξ t):=by
    have he : ξ t=(fun _=>GramCov.InitialTransient.actualTransientRow p q (a+1) k truth Ac Bc S W cP s_init 0 0 t):=funext (hdet t)
    rw [he]
    exact measurable_const
  have hE : MeasurableSet[Fglobal N] E:=
    source_terminal_data_adapted Fglobal p q (a+1) k truth Γ Ac Bc hAc P cP Fn cn Vk s_init rg wg
      hData.1 hData.2.2.1 ξ hξm Zprior L Lstar ζ n j hL
  have hLN : Measurable[Fglobal N] L:=hL.mono (Fglobal.mono (by dsimp [N];omega)) le_rfl
  have hEntry (ω : Ω×(ℕ→ℝ)) (he : ω∈E):=
    source_terminal_data_canonical_conditions p q (a+1) k truth Ac Bc S W hbij P cP Fn cn Vk s_init rg wg ξ Zprior L Lstar ζ n j ω he
  have hLlo : ∀ω∈E,Lstar≤L ω:=fun ω he=>(hEntry ω he).1
  have hLhi : ∀ω∈E,L ω≤1+‖euclideanOperator (Γᵀ*(Paper002.closedRun p q truth s_init (fun t=>rg t ω) (fun t=>wg t ω) N).1.2*Γ)‖:=
    fun ω he=>(hEntry ω he).2.1
  obtain ⟨hCmeas,hCprob⟩:=hCapture N ((a+1)+(k+1)) Vk hTropp E L hE hLN hLlo hLhi
    (fun ω he=>(hEntry ω he).2.2.1)
    (fun ω he=>(hEntry ω he).2.2.2.1)
    (fun ω he=>by simpa only [one_mul,crossPrefix] using (hEntry ω he).2.2.2.2)
  have heq:=source_canonical_capture_restart p q (a+1) k truth Ac Bc S W hbij s_init rg wg N δ
  rw [heq] at hCmeas hCprob
  exact ⟨hCmeas,hCprob⟩
end GramCov.RecordMeasure
