import Paper.SourceTerminalFixedKernel
set_option autoImplicit false
set_option maxHeartbeats 28000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
  GramCov.AuxiliaryScore GramCov.GlobalActual MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal ProbabilityTheory Classical Topology
open Paper002.Moment.BurstWindow
-- main.tex332-337,350-365. The actual fixed-kernel capture cell has the exact deterministic transient used by the burst data.
theorem source_actual_arx_capture_cell {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W)
    (cP : Fin (a+1)→ℕ→ℝ)
    (hcPlaw : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=
      (sourceWhitenedTransferNumerator p (q+1) (a+1) D S W i:PowerSeries ℝ))
    (aBound b : ℕ)
    (s_init : Paper002.ClosedState p q) (hInit : s_init.1.2.PosDef)
    (σ s γ : ℝ) (hσ : 0<σ^2) (hs : 2<s) (hs4 : s≤4)
    (hγ : γ<1) (hγs : 1<γ*s/2)
    (Fbase : Filtration ℕ mΩ) (rbase wbase : ℕ→Ω→ℝ)
    (hr : ∀j,Measurable[Fbase 0] (rbase j))
    (hw : ∀j,Measurable[Fbase (j+1)] (wbase j))
    (hmean : ∀j,μ[wbase j|Fbase j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,positiveConditionalMoment (Fbase j) μ (fun ω=>ENNReal.ofReal (wbase j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (δtarget : ℝ) (hδtarget : 0<δtarget) :
    letI : IsProbabilityMeasure (signPathMeasure σ):=sign_path_probability σ
    let μc:=μ.prod (signPathMeasure σ)
    let hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
    let P:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
    let ef : Fin (a+1)⊕Fin (k+1)≃Fin ((a+1)+(k+1)):=finSumFinEquiv
    let originalPrior:=Matrix.reindex ef.symm ef.symm (Γᵀ*s_init.1.2*Γ)
    let Fn:=sourceNoiseMatrix (a+1) Bc W
    let cn:=sourceNoiseImpulse (a+1) Bc W
    let Fglobal:=productFiltration Fbase signFiltration
    let rg:=fun t (z : Ω×(ℕ→ℝ))=>boundedReference (aBound:ℝ) (rbase t) z.1
    let wg:=continuedNoise μ Fbase wbase s 0 (ENNReal.ofReal (b:ℝ))
    let ξ:=fun n (_ : Ω×(ℕ→ℝ))=>GramCov.InitialTransient.actualTransientRow p q (a+1) k truth Ac Bc S W cP s_init 0 0 n
    ∃δ Lstar ζ : ℝ,0<δ ∧ δ≤δtarget ∧ 1≤Lstar ∧ 0<ζ ∧
      ∀(Vk : Matrix (Fin (p+(q+1))) (Fin ((a+1)+(k+1))) ℝ)(n j : ℕ)(L : (Ω×(ℕ→ℝ))→ℝ),
      Measurable[Fglobal (n+(p+(q+1)))] L→
      (∀i : Fin (p+(q+1)-1),NormalizedMatrixLowerBound μc (residueFiltration
        (GramCov.shiftedFiltration Fglobal (n+(p+(q+1))+j))
        ((2*(p+(q+1)))-(p+(q+1)-1)+i.val) (p+(q+1)-1)) ((a+1)+(k+1)+1))→
      let Entry:={ω | sourceTerminalData p q (a+1) k truth Γ Ac Bc P cP Fn cn Vk
        s_init rg wg ξ originalPrior.toBlocks₁₂ L Lstar ζ n j ω}
      let C:={ω | ∀l : ℕ,‖WithLp.toLp 2 (coordinateVector (canonicalError p q (a+1) k truth
        (Paper002.closedRun p q truth s_init (fun t=>rg t ω) (fun t=>wg t ω)
          (n+(p+(q+1))+j+l)).1.1 Ac Bc S W hbij))‖<δ}
      MeasurableSet C ∧
      (∀ᵐω∂μc,ω∈Entry→(1/2:ℝ)≤μc[C.indicator (fun _=>(1:ℝ))|Fglobal (n+(p+(q+1))+j)] ω) := by
  classical
  dsimp only
  letI : IsProbabilityMeasure (signPathMeasure σ):=sign_path_probability σ
  obtain ⟨Kinv,Cb,ρ,Kprior,U,l,c1,C1,Rslow,hKi,hCb,hρ,hρ1,hcs,hcP,hKprior,hU,hl,hc1,hC1,hRsm,hRsn,hRst,hRsratio,hCapture⟩:=
    source_terminal_fixed_kernel_capture_probability μ p q a k hp truth D Ac Bc hD hDdeg
      hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW cP hcPlaw aBound b
      s_init hInit σ s γ hσ hs hs4 hγ hγs
  obtain ⟨δ,hδ,hδle,Lstar,ζ,hLstar,hζ,hCap⟩:=hCapture δtarget hδtarget
  obtain ⟨ξ,Cξ,hCξ,hgeom,hdet,hrows,hCap⟩:=hCap Fbase rbase wbase hr hw hmean hvar
  have hξ : ξ=(fun n (_ : Ω×(ℕ→ℝ))=>GramCov.InitialTransient.actualTransientRow p q (a+1) k truth Ac Bc S W cP s_init 0 0 n):=by
    funext n ω
    exact hdet n ω
  subst ξ
  exact ⟨δ,Lstar,ζ,hδ,hδle,hKprior.trans hLstar,hζ,hCap⟩
end GramCov.RecordMeasure
