import Paper.SourceUniformGlobalB3After
import Paper.SourceLocalCaptureProbability
import Paper.SourceCanonicalGainRadius
set_option autoImplicit false
set_option maxHeartbeats 28000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
  GramCov.AuxiliaryScore MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal ProbabilityTheory Classical Topology
open Paper002.Moment.BurstWindow
theorem source_uniform_global_record_capture_probability_after {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
      ∀c0 : ℝ,0<c0→c0≤c1→∀δtarget : ℝ,0<δtarget→∃δ : ℝ,0<δ ∧ δ≤δtarget ∧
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
      let Entry : Set Ω:={ω|ω∈E ∧ Lstar≤L ω ∧ D0 ω/L ω≤ζ}
      MeasurableSet Entry ∧
      MeasurableSet {ω|∀N : ℕ,‖WithLp.toLp 2 (e N ω)‖<δ} ∧
      (∀ᵐω∂μ,ω∈Entry→(1/2:ℝ)≤μ[{ω|∀N : ℕ,‖WithLp.toLp 2 (e N ω)‖<δ}.indicator (fun _=>(1:ℝ))|ℱ 0] ω) := by
  classical
  dsimp only
  let hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
  have hb : truth (Fin.natAdd p 0)≠0:=by
    have hBfn : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0:=by
      intro z hz
      simpa only [←hmodelB,input_polynomial_ofFn] using hmin z hz
    have hz:=hBfn 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero,trueInputCoefficients] using hz
  obtain ⟨cP,Kinv,Cb,ρ,Kprior,U,l,c1,C1,Rslow,hKi,hCb,hρ,hρ1,hcs,hcP,hKprior,hU,hl,hc1,hC1,hRsm,hRsn,hRst,hRsratio,hB3⟩:=
    source_uniform_global_record_b3_probability_after μ p q a k hp truth D Ac Bc hD hDdeg
      hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY
      s_init hInit K0 κ s K γ (1/16) hκ hs hs4 hK hγ hγs (by norm_num)
  refine ⟨cP,Kinv,Cb,ρ,Kprior,U,l,c1,C1,Rslow,hKi,hCb,hρ,hρ1,hcs,hcP,hKprior,hU,hl,hc1,hC1,hRsm,hRsn,hRst,hRsratio,?_⟩
  intro c0 hc0 hc01 δtarget hδtarget
  obtain ⟨δB,hδB,hB3⟩:=hB3 c0 hc0
  obtain ⟨δg,hδg,hgain⟩:=GramCov.Nonexit.source_canonical_gain_radius p q (a+1) k truth Ac Bc S W hbij hb
  let δ:=min δB (min δg δtarget)
  have hδ : 0<δ:=lt_min hδB (lt_min hδg hδtarget)
  have hminB : ∀z : ℂ,‖z‖≤1→((impulseInputPolynomial p q truth).map Complex.ofRealHom).eval z≠0:=by simpa only [hmodelB] using hmin
  obtain ⟨Lscore,hLscore,hCapture⟩:=GramCov.Nonexit.source_actual_local_capture_probability p q (a+1) k truth Ac Bc S W hbij hminB
    Y c0 c1 C1 s K δ hY hc1 hc01 hC1.le hs hK hδ (1/8) (1/8) (by norm_num)
  refine ⟨δ,hδ,(min_le_right δB (min δg δtarget)).trans (min_le_right δg δtarget),?_⟩
  obtain ⟨Lb,ζb,hLb,hζb,hB3⟩:=hB3 1 (1/16) zero_lt_one (by norm_num)
  let Lstar:=max Lb Lscore
  let ζ:=min ζb (min 1 (δ^2/16))
  refine ⟨Lstar,ζ,hLb.trans (le_max_left _ _),lt_min hζb (lt_min zero_lt_one (div_pos (sq_pos_of_pos hδ) (by norm_num))),?_⟩
  intro Mstart Fglobal rg wg hr hrY hw hmean hvar hhigh
  obtain ⟨ξ,Cξ,hCξ,hξ,hrows,hB3⟩:=hB3 Mstart Fglobal rg wg hr hrY hw hmean hvar hhigh
  refine ⟨ξ,Cξ,hCξ,hξ,hrows,?_⟩
  intro Nglobal kernelDim Vk hMN
  let ℱ:=GramCov.shiftedFiltration Fglobal Nglobal
  let s₀:=fun ω=>Paper002.closedRun p q truth s_init (fun j=>rg j ω) (fun j=>wg j ω) Nglobal
  let r:=fun j ω=>rg (Nglobal+j) ω
  let w:=fun j ω=>wg (Nglobal+j) ω
  let H:=fun ω=>1+‖euclideanOperator (Γᵀ*(s₀ ω).1.2*Γ)‖
  intro hTropp E L hE hLm hLK hHL
  let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let e:=fun j ω=>coordinateVector (canonicalError p q (a+1) k truth (run j ω).1.1 Ac Bc S W hbij)
  let M:=fun j ω=>Γᵀ*(run j ω).1.2*Γ
  let V:=fun j ω=>e j ω ⬝ᵥ(M j ω*ᵥe j ω)
  let D0:=fun ω=>1+V 0 ω+‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2+Rslow (L ω)+Real.log (H ω/L ω)
  intro hprior hentry hZ
  obtain ⟨Eβ,hEβm,hEβn,Gbudget,hGb,hPb,hGbudget,G,hG,hEntryB,hPG,hCompare⟩:=hB3 Nglobal kernelDim Vk hMN hTropp E L hE hLm hLK hHL hprior hentry hZ
  let Entry : Set Ω:={ω|ω∈E ∧ Lstar≤L ω ∧ D0 ω/L ω≤ζ}
  have hSub (ω : Ω) (he : ω∈Entry) : ω∈{ω|ω∈E ∧ Lb≤L ω ∧ D0 ω/L ω≤ζb}:=
    ⟨he.1,(le_max_left Lb Lscore).trans he.2.1,he.2.2.trans (min_le_left _ _)⟩
  have hsm : Measurable[ℱ 0] s₀:=GramCov.Restart.source_restart_initial_adapted Fglobal p q truth (fun _=>s_init) measurable_const rg wg hr hw Nglobal
  have hHm : Measurable[ℱ 0] H:=GramCov.AuxiliaryScore.initial_prior_clock_measurable (ℱ 0) _
    (@fixed_congruence_measurable Ω (ℱ 0) _ _ Γ _ hsm.fst.snd)
  have hVm : Measurable[ℱ 0] (V 0):=@initial_coordinate_energy_measurable Ω (ℱ 0) p q (a+1) k truth Ac Bc S W hbij s₀ hsm
  have hMm : Measurable[ℱ 0] (fun ω=>‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2):=
    (@euclidean_norm_measurable Ω (ℱ 0) _ _ (@physical_history_measurable Ω (ℱ 0) p q s₀ hsm)).pow_const 2
  have hDm : Measurable[ℱ 0] D0:=(((measurable_const.add hVm).add hMm).add (hRsm.comp hLm)).add ((hHm.div hLm).log)
  have hEnt : MeasurableSet[ℱ 0] Entry:=hE.inter ((measurableSet_le measurable_const hLm).inter (measurableSet_le (hDm.div hLm) measurable_const))
  have hL1 (ω : Ω) (he : ω∈Entry) : 1≤L ω:=hKprior.trans (hLK ω he.1)
  have hI (ω : Ω) : (s₀ ω).1.2.PosDef:=Paper002.closed_information_positive p q truth s_init hInit (fun j=>rg j ω) (fun j=>wg j ω) Nglobal
  have hVeq (ω : Ω) : V 0 ω=Paper002.energy (s₀ ω).1.2 ((s₀ ω).1.1-truth):=by
    simpa only [run,Paper002.closedRun] using source_coordinate_energy_identity p q (a+1) k truth (s₀ ω).1.1 Ac Bc S W hbij (s₀ ω).1.2
  have hVn (ω : Ω) : 0≤V 0 ω:=by rw [hVeq];exact (hI ω).posSemidef.2 _
  have hLogn (ω : Ω) (he : ω∈Entry) : 0≤Real.log (H ω/L ω):=
    Real.log_nonneg ((one_le_div (zero_lt_one.trans_le (hL1 ω he))).mpr (hHL ω he.1))
  have hVD (ω : Ω) (he : ω∈Entry) : V 0 ω≤D0 ω:=by
    dsimp only [D0]
    linarith only [sq_nonneg ‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖,hRsn (L ω),hLogn ω he]
  have hlogD (ω : Ω) (he : ω∈Entry) : Real.log (H ω/L ω)≤D0 ω:=by
    dsimp only [D0]
    linarith only [hVn ω,sq_nonneg ‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖,hRsn (L ω)]
  obtain ⟨hrN,hwN,hmeanN,hvarN,hhighN⟩:=GramCov.Restart.source_restart_noise_data_after Mstart μ Fglobal rg wg κ s K hr hw hmean hvar hhigh Nglobal hMN
  have hp:=hCapture μ ℱ Entry hEnt s₀ hsm r w hrN (fun j ω he=>hrY (Nglobal+j) ω) hwN (fun ω _=>hI ω) L H hLm hHm hL1
    (fun ω he=>hHL ω he.1) G hG
    (fun ω he=>hprior ω he.1)
    (fun ω he=>by
      rw [←hVeq]
      exact ((div_le_div_of_nonneg_right (hVD ω he) (zero_lt_one.trans_le (hL1 ω he)).le).trans he.2.2).trans
        ((min_le_right ζb (min 1 (δ^2/16))).trans (min_le_right 1 (δ^2/16))))
    (by
      filter_upwards [hCompare] with ω hc
      intro hg he N hpast
      refine ((hc hg (hSub ω he)).2 N ?_ ?_ ?_).2
      · intro j hj
        exact (hpast j hj).1.le.trans (min_le_left _ _)
      · intro j hj
        exact hgain (run j ω) ((hpast j hj).1.le.trans ((min_le_right δB (min δg δtarget)).trans (min_le_left δg δtarget)))
      · intro j hj
        exact (hpast j hj).2)
    hmeanN hhighN
    (fun ω he=>(le_max_right Lb Lscore).trans he.2.1)
    (fun ω he=>((div_le_div_of_nonneg_right (hlogD ω he) (zero_lt_one.trans_le (hL1 ω he)).le).trans he.2.2).trans
      ((min_le_right ζb (min 1 (δ^2/16))).trans (min_le_left 1 (δ^2/16))))
    (by
      filter_upwards [hPG] with ω hh
      intro he
      have ht:=hh (hSub ω he)
      norm_num at ht ⊢
      exact ht)
  refine ⟨(ℱ.le 0) _ hEnt,hp.1,?_⟩
  filter_upwards [hp.2] with ω hh
  intro he
  have ha:=hh he
  norm_num at ha ⊢
  linarith only [ha]

end GramCov.RecordMeasure
