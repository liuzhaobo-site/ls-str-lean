import Paper.SourceGlobalB3Complete
import Paper.SourceUniformB3Entry
import Paper.SourceRestartNoiseAfter
set_option autoImplicit false
set_option maxHeartbeats 28000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
  GramCov.AuxiliaryScore MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal ProbabilityTheory Classical Topology
open Paper002.Moment.BurstWindow
theorem source_uniform_global_record_b3_probability_after {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    (κ s K γ η0 : ℝ) (hκ : 0<κ) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K)
    (hγ : γ<1) (hγs : 1<γ*s/2) (hη0 : 0<η0) :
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
      ∀c0 : ℝ,0<c0→∃δ : ℝ,0<δ ∧
      ∀ε η : ℝ,0<ε→0<η→∃Lstar ζ : ℝ,Kprior≤Lstar ∧ 0<ζ ∧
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
      (∀ω∈E,Kprior≤L ω)→(∀ω∈E,L ω≤H ω)→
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
      (∀ω∈E,(V 0 ω+‖WithLp.toLp 2 (aN ω)‖^2+1+Real.log (1+H ω/L ω))/L ω≤1/(2*(Cb+1)))→
      (∀ω∈E,‖euclideanOperator (Z ω)‖≤K0*L ω)→
      ∃Eβ : Ω→ℝ,Measurable Eβ ∧ (∀ω,0≤Eβ ω) ∧
      let Entry : Set Ω:={ω|ω∈E ∧ Lstar≤L ω ∧ D0 ω/L ω≤ζ}
      ∃Gbudget : Set Ω,MeasurableSet Gbudget ∧
      (∀ᵐω∂μ,ω∈Entry→1-η≤μ[Gbudget.indicator (fun _=>(1:ℝ))|ℱ 0] ω) ∧
      (∀ᵐω∂μ,ω∈Gbudget→ω∈Entry→Eβ ω≤ε*L ω) ∧
      ∃G : Set Ω,MeasurableSet G ∧ MeasurableSet[ℱ 0] Entry ∧
      (∀ᵐω∂μ,ω∈Entry→1-(η0+η)≤μ[G.indicator (fun _=>(1:ℝ))|ℱ 0] ω) ∧
      ∀ᵐω∂μ,ω∈G→ω∈Entry→Eβ ω≤ε*L ω ∧ ∀N : ℕ,
        (∀j<N,‖WithLp.toLp 2 (e j ω)‖≤δ)→(∀j<N,Paper002.closedGain p q (run j ω)≠0)→
        (∀j<N,∀x,c0*(x ⬝ᵥ(BB j ω*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))→
        (l*Real.log (1+(N:ℝ)/H ω)-Eβ ω≤∑j∈Finset.range N,‖WithLp.toLp 2 (ESᵀ*ᵥe j ω)‖^2 ∧
        (∑j∈Finset.range N,‖WithLp.toLp 2 (ESᵀ*ᵥe j ω)‖^2)≤U*Real.log (1+(N:ℝ)/H ω)+Eβ ω) ∧
        ∀x,c1*(x ⬝ᵥ(BB N ω*ᵥx))≤x ⬝ᵥ(M N ω*ᵥx) ∧ x ⬝ᵥ(M N ω*ᵥx)≤C1*(x ⬝ᵥ(BB N ω*ᵥx)) := by
  dsimp only
  let hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
  have hBfn : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0:=by
    intro z hz
    simpa only [←hmodelB,input_polynomial_ofFn] using hmin z hz
  have hb : truth (Fin.natAdd p 0)≠0:=by
    have hz:=hBfn 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero,trueInputCoefficients] using hz
  have hminaeval : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z (D*Bc)≠0:=by
    intro z hz
    simpa only [Polynomial.aeval_def,Polynomial.eval_map] using hmin z hz
  obtain ⟨cP,Kinv,Cb,ρ,hKi,hCb,hρ,hρ1,hcs,hcP,hInv⟩:=source_global_record_inverse_with_rows_on_entry p q a k truth D Ac Bc (D*Bc)
    hp hmodelA hmodelB rfl hminaeval hb hAc hA hB hsize S hS W hW hbij s_init hInit Y hY
  obtain ⟨Kprior,U,l,c1,C1,Rslow,hKprior,hU,hl,hc1,hC1,hRsm,hRsn,hRst,hRsratio,hLocal⟩:=source_uniform_b3_entry_probability μ p q a k hp truth D Ac Bc hD hDdeg
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY κ s K γ (Kinv+|K0|+1) η0 hκ hs hs4 hK hγ hγs (by positivity) hη0
  refine ⟨cP,Kinv,Cb,ρ,Kprior,U+1,l,c1,C1,Rslow,hKi,hCb,hρ,hρ1,hcs,hcP,hKprior,by positivity,hl,hc1,hC1,hRsm,hRsn,hRst,hRsratio,?_⟩
  intro c0 hc0
  obtain ⟨δ,hδ,hLocal⟩:=hLocal c0 hc0
  refine ⟨δ,hδ,?_⟩
  intro ε η hε hη
  obtain ⟨Lstar,ζ,hLs,hζ,hLocal⟩:=hLocal ε η hε hη
  refine ⟨Lstar,ζ,hLs,hζ,?_⟩
  intro Mstart Fglobal rg wg hr hrY hw hmean hvar hhigh
  obtain ⟨ξ,Cξ,hCξ,hξ,hrows,hInv⟩:=hInv Ω rg wg
  refine ⟨ξ,Cξ,hCξ,hξ,hrows,?_⟩
  intro Nglobal kernelDim Vk hMN
  let ℱ:=GramCov.shiftedFiltration Fglobal Nglobal
  let s₀:=fun ω=>Paper002.closedRun p q truth s_init (fun j=>rg j ω) (fun j=>wg j ω) Nglobal
  let r:=fun j ω=>rg (Nglobal+j) ω
  let w:=fun j ω=>wg (Nglobal+j) ω
  let H:=fun ω=>1+‖euclideanOperator (Γᵀ*(s₀ ω).1.2*Γ)‖
  intro hTropp E L hE hLm hLK hHL
  intro hprior hentry hZ
  have hsm : Measurable[ℱ 0] s₀:=GramCov.Restart.source_restart_initial_adapted Fglobal p q truth (fun _=>s_init) measurable_const rg wg hr hw Nglobal
  obtain ⟨hrN,hwN,hmeanN,hvarN,hhighN⟩:=GramCov.Restart.source_restart_noise_data_after Mstart μ Fglobal rg wg κ s K hr hw hmean hvar hhigh Nglobal hMN
  have hI (ω : Ω) : (s₀ ω).1.2.PosDef:=Paper002.closed_information_positive p q truth s_init hInit (fun j=>rg j ω) (fun j=>wg j ω) Nglobal
  have hHm : Measurable[ℱ 0] H:=GramCov.AuxiliaryScore.initial_prior_clock_measurable (ℱ 0) _
    (@fixed_congruence_measurable Ω (ℱ 0) _ _ Γ _ hsm.fst.snd)
  have hVnonneg (ω : Ω) : 0≤coordinateVector (canonicalError p q (a+1) k truth (s₀ ω).1.1 Ac Bc S W hbij) ⬝ᵥ
      ((Γᵀ*(s₀ ω).1.2*Γ)*ᵥcoordinateVector (canonicalError p q (a+1) k truth (s₀ ω).1.1 Ac Bc S W hbij)):=
    (rectangular_congruence_positive Γ (s₀ ω).1.2 (hI ω) (source_coordinate_bijective p q (a+1) k Ac Bc S W hbij).1).posSemidef.2 _
  have hR:=hInv Nglobal E L
    (fun ω=>coordinateVector (canonicalError p q (a+1) k truth (s₀ ω).1.1 Ac Bc S W hbij) ⬝ᵥ
      ((Γᵀ*(s₀ ω).1.2*Γ)*ᵥcoordinateVector (canonicalError p q (a+1) k truth (s₀ ω).1.1 Ac Bc S W hbij)))
    H (1/(2*(Cb+1))) K0 kernelDim Vk (fun j ω _=>hrY (Nglobal+j) ω) le_rfl
    (fun ω he=>⟨zero_lt_one.trans_le (hKprior.trans (hLK ω he)),hVnonneg ω,by dsimp only [H];positivity⟩)
    (fun ω he x=>by simpa only [coordinate_square_euclidean] using hprior ω he x)
    (by simpa only [Paper002.closedRun] using hentry) hZ
  have hFinal:=hLocal ℱ hTropp E s₀ r w H L hE (fun ω _=>hI ω) hsm hrN (fun j ω=>hrY (Nglobal+j) ω)
    hwN hmeanN hvarN hhighN hHm hLm hLK hHL hprior (fun _ _=>rfl)
    (fun t ω he=>by
      have hbR:=hR ω he t 0 le_rfl
      simp only [zero_smul,add_zero] at hbR
      apply hbR.trans
      apply div_le_div_of_nonneg_right
      · have hh:=le_abs_self K0
        linarith
      · have hLpos : 0<L ω:=zero_lt_one.trans_le (hKprior.trans (hLK ω he))
        positivity)
  obtain ⟨Eβ,hEβm,hEβn,Gbudget,hGb,hPb,hGoodBudget,G,hG,hEntry,hP,hGood⟩:=hFinal
  refine ⟨Eβ,hEβm,hEβn,Gbudget,hGb,hPb,hGoodBudget,G,hG,hEntry,hP,?_⟩
  filter_upwards [hGood] with ω hgood
  intro hg he
  have hd:=hgood hg he
  refine ⟨hd.1,?_⟩
  intro N hball hgain hcompare
  have hh:=hd.2 N hball hgain hcompare
  refine ⟨⟨hh.1.1,?_⟩,hh.2⟩
  have hHpos : 0<H ω:=by dsimp only [H];positivity
  have hell : 0≤Real.log (1+(N:ℝ)/H ω):=Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hHpos.le))
  nlinarith only [hh.1.2,hell]

end GramCov.RecordMeasure
