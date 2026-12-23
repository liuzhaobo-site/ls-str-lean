import Paper.SourceArxCaptureCell
import Paper.SourceActualCountableFirstStage
import Paper.SourceProductFirstStage
import Paper.SourceFixedTransientData
import Paper.SourceDelayedCanonicalBurst
import Paper.SourceMainExponentChoice
import Paper.SourceWholeTransitionConditional
import Paper.LocalizedNineThirtyTwo
import Paper.CommonStability
set_option autoImplicit false
set_option maxHeartbeats 50000000
namespace GramCov.GlobalActual
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Asymptotics Paper002 Paper002.Moment
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.FrozenTracking
open Paper002.Moment.BurstWindow Paper002.Moment.GuoGlobal
open scoped BigOperators ProbabilityTheory ENNReal Topology
universe u
-- main.tex350-365. All three actual stages and countable cells are constructed internally; original Guo and Tropp remain explicit accepted premises.
theorem source_actual_canonical_arx_main_nine_thirty_two (guo : GuoRegularizedLSBounds.{u})
    {Ω : Type u} [mΩ : MeasurableSpace Ω]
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

    (s_init : Paper002.ClosedState p q) (hI : s_init.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hmean : ∀j,μ[w j|Paper002.fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (|w j ω|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hdefined : ∀ᵐω∂μ,∀j,Paper002.closedGain p q
      (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0)
    (hTropp : ∀N : ℕ,∀i : Fin (p+(q+1)-1),NormalizedMatrixLowerBound (μ.prod (signPathMeasure σ))
      (residueFiltration (GramCov.shiftedFiltration (productFiltration
        (Paper002.fullReferenceFiltration r w hr hw) signFiltration) N)
        ((2*(p+(q+1)))-(p+(q+1)-1)+i.val) (p+(q+1)-1)) ((a+1)+(k+1)+1)) :
    ∀ᵐω∂μ,
      ((fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j)^2)
        =o[atTop] (fun n=>(n:ℝ))) ∧
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s_init (fun j=>r j ω) (fun j=>w j ω))
        =O[atTop] (fun n=>(n:ℝ))) ∧
      (let e:=fun n=>(∑j∈Finset.range n,
        (((Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j).2.1 0)^2+
          (Paper002.closedInput p q (Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j) (r j ω))^2))/(n:ℝ)
       ∃K : ℝ,0<K ∧ IsBoundedUnder (·≤·) atTop e ∧ limsup e atTop≤K) ∧
      Tendsto (fun n=>(∑j∈Finset.range n,
        ((Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) (j+1)).2.1 0-r j ω)^2)/(n:ℝ))
        atTop (𝓝 (σ^2)) := by
  classical
  letI : IsProbabilityMeasure (signPathMeasure σ):=sign_path_probability σ
  let μc:=μ.prod (signPathMeasure σ)
  let F:=Paper002.fullReferenceFiltration r w hr hw
  let H:=productFiltration F signFiltration
  have hrF (j : ℕ) : Measurable[F 0] (r j):=Paper002.full_reference_measurable r w hr hw j 0
  have hwF (j : ℕ) : Measurable[F (j+1)] (w j):=Paper002.full_reference_innovation_measurable r w hr hw j
  have hbij:=actual_parameter_map_bijective p q (a+1) k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  have hBoriginal : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0:=by
    intro z hz
    have hh:=hmin z hz
    simpa only [←hmodelB,input_polynomial_ofFn,GramCov.GrowthState.trueInputCoefficients] using hh
  have hminFull : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z (D*Bc)≠0:=by
    intro z hz
    simpa only [Polynomial.aeval_def,Polynomial.eval_map] using hmin z hz
  have hFactors:=factored_minimum_phase (D*Bc) D Bc rfl hminFull
  have hAcdegree : Ac.natDegree≤p:=by rcases hA with hh|hh;simpa [hh] using Nat.zero_le p;omega
  have hBcdegree : Bc.natDegree<q+1:=by omega
  have hBcstrong : Bc.natDegree<a+1:=by omega
  have hpoly : Polynomial.ofFn (a+1) (Polynomial.toFn (a+1) Bc)=Bc:=Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hBcstrong
  obtain ⟨s,γ,γ₁,hs,hsν,hs3,hγ,hγ1,hγs,hγγ₁,hγ₁⟩:=source_main_exponent_choice ν hν
  have hs0 : 0≤s:=by linarith
  have hγ0 : 0<γ:=lt_trans (div_pos (by norm_num) (by linarith : 0<ν)) hγ
  have hγγ₁' : γ<γ₁:=by linarith
  have hγ₁0 : 0<γ₁:=by linarith
  have hs4 : s≤4:=by linarith
  obtain ⟨δtarget,hδtarget,hGlobal⟩:=source_delayed_canonical_burst_recovery guo p q truth hBoriginal
    (a+1) k Ac Bc S W hbij
  obtain ⟨ρ,C,hρ,hρ1,hC,hgeom,huniq⟩:=GramCov.InitialTransient.source_actual_transient_fixed_data.{u}
    p q a k truth D Ac Bc hp hmodelA hmodelB hminFull hAc hA hB hsize S hS W hW cP hcPlaw s_init
  let χ:=fun n=>GramCov.InitialTransient.actualTransientRow p q (a+1) k truth Ac Bc S W cP s_init 0 0 n
  let Tfilter:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
  let Fz:=sourceNoiseMatrix (a+1) Bc W
  let cz:=sourceNoiseImpulse (a+1) Bc W
  let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
  let e : Fin ((a+1)+(k+1))≃Fin (p+(q+1)):=finCongr (by omega)
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let P:=Matrix.reindex e.symm e.symm (rangeProjection (actualImpulseGram p q truth Γs (p+(q+1)))
    (actual_impulse_gram_positive p q truth Γs (p+(q+1))))
  let Vk:=Γ*(1-P)
  let ef : Fin (a+1)⊕Fin (k+1)≃Fin ((a+1)+(k+1)):=finSumFinEquiv
  let Zprior:=(Matrix.reindex ef.symm ef.symm (Γᵀ*s_init.1.2*Γ)).toBlocks₁₂
  let rg:=fun (ab : ℕ×ℕ) j (z : Ω×(ℕ→ℝ))=>boundedReference (ab.1:ℝ) (r j) z.1
  let wg:=fun (ab : ℕ×ℕ)=>continuedNoise μ F w s 0 (ENNReal.ofReal (ab.2:ℝ))
  have hcapcells (ab : ℕ×ℕ):=source_actual_arx_capture_cell μ p q a k hp truth D Ac Bc hD hDdeg
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW cP hcPlaw ab.1 ab.2
    s_init hI σ s γ hσ hs hs4 hγ1 hγs F r w hrF hwF hmean hvar δtarget hδtarget
  choose δ Lstar ζ hδ hδle hLstar hζ hCap using hcapcells
  obtain ⟨Mlyap,δlyap,Clyap,κlyap,hMlyap,hδlyap,hClyap,hκlyap,hκlyap1,hcommon⟩:=
    GramCov.LocalEnergy.actual_common_stable_energy p q truth hBoriginal
  have hTfactory (ab : ℕ×ℕ) (j : ℕ):=source_burst_data_whole_success_conditional (μ:=μc)
    p q a k e truth hBoriginal Ac Bc S W hbij hAc D hmodelA hmodelB hFactors.1 hDdeg hAcdegree hBcdegree hFactors.2
    Tfilter cP hcPlaw (Polynomial.toFn (a+1) Bc) hpoly (-W) hW.neg
    ρ hρ.le hρ1 γ hγ0.le hγ1
    Mlyap δlyap Clyap κlyap hMlyap hδlyap hClyap hκlyap hκlyap1 hcommon (1/((j:ℝ)+1)) ((j:ℝ)+1) (ab.1:ℝ) (σ^2) s (max (ab.2:ℝ) (|σ|^s))
    (by positivity) (by positivity) hσ hs hs4 (le_max_of_le_left (Nat.cast_nonneg _)) (Nat.cast_nonneg _) hγs
    γ γ₁ hγ0.le hγγ₁' hγ₁0 hγ₁
  choose c eps hc heps hTransition using hTfactory
  have hCut (ab : ℕ×ℕ) (j : ℕ):=Filter.eventually_atTop.mp (hTransition ab j (Lstar ab) (ζ ab) (hζ ab))
  choose cutoff hcut using hCut
  have hAux (ab : ℕ×ℕ):=source_zero_clock_bounded_continued_data μ F r w hrF hwF σ s hσ hmean hvar ab.1 ab.2
  have hTerminal (ab : ℕ×ℕ) (grid n : ℕ) (hn : cutoff ab grid≤n):=
    hcut ab grid n hn H s_init (rg ab) (wg ab) hI (hAux ab).1 (hAux ab).2.1 (hAux ab).2.2.1
      (fun t _=>(hAux ab).2.2.2.1 t) (fun t _=>(hAux ab).2.2.2.2.1 t) (fun t _=>(hAux ab).2.2.2.2.2 t)
      χ C hC hgeom Zprior
  have hfirst:=source_actual_countable_first_stage guo p q truth hp a k Ac Bc D hmodelA hDdeg hmodelB hcop hAc hBc
    hA hB htight hsize S hS W hW hBoriginal cP hcPlaw μ s_init r w hr hw hI σ ν γ γ₁ hσ hν hγ hγ1 hγγ₁ hγ₁
    hmean hvar hhigh href hdefined (fun t (_ : Ω)=>χ t) (fun _=>C) ρ hρ.le hρ1 (fun _=>hC) (fun t _=>hgeom t)
    Zprior (fun _=>measurable_const) measurable_const s hs0 hsν.le eps heps
  let RawG:=fun n : ℕ=>{ω | (∑j∈Finset.range (p+(q+1)),w (n+j) ω^2)≤4*((p+(q+1):ℕ):ℝ)*σ^2}
  let Data:=sourceBurstData p q (a+1) k truth P Γ Ac Bc Tfilter cP Fz cz s_init r w (fun t _=>χ t) (fun _=>C) ρ γ Zprior
  let Bcells : ((ℕ×ℕ)×(ℕ×ℕ))→Set Ω:=fun i=>{ω | ∀n,i.2.2≤n→ω∈sourceBurstEligible p q truth s_init r w γ₁ n→ω∈RawG n→
    Data (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) (eps i.1 i.2.1) n ω}
  let Dbase : ((ℕ×ℕ)×(ℕ×ℕ))→Set Ω:=fun i=>Paper002.jointLocalization μ F r w s i.1∩Bcells i
  let Abase : ((ℕ×ℕ)×(ℕ×ℕ))→ℕ→Set Ω:=fun i n=>if i.2.2≤n then sourceBurstEligible p q truth s_init r w γ₁ n∩
    ({ω | ∀j,|r j ω|≤(i.1.1:ℝ)}∩{ω | (23/24:ℝ)≤(μ[(Dbase i).indicator (fun _=>(1:ℝ))|F n]) ω}) else ∅
  let GGbase : ((ℕ×ℕ)×(ℕ×ℕ))→ℕ→Set Ω:=fun i n=>RawG n∩(sourceBurstEligible p q truth s_init r w γ₁ n∩
    ({ω | Data (1/((i.2.1:ℝ)+1)) ((i.2.1:ℝ)+1) (eps i.1 i.2.1) n ω}∩
    (sourceMomentPrefixKeep μ F w s i.1.2 (n+(p+(q+1)))∩{ω | ∀j,|r j ω|≤(i.1.1:ℝ)})))
  rcases hfirst with ⟨hDmeas,hDlocal,hcover,hAmeas,hGmeas,hpGbase,hlate⟩
  let I:=ULift.{u} ((ℕ×ℕ)×(ℕ×ℕ))
  let Dcells : I→Set Ω:=fun i=>Dbase i.down
  let A : I→ℕ→Set Ω:=fun i n=>if cutoff i.down.1 i.down.2.1≤n then Abase i.down n else ∅
  let G : I→ℕ→Set (Ω×(ℕ→ℝ)):=fun i n=>if cutoff i.down.1 i.down.2.1≤n then Prod.fst ⁻¹' GGbase i.down n else ∅
  let T : I→ℕ→ℕ→Set (Ω×(ℕ→ℝ)):=fun i n j=>if cutoff i.down.1 i.down.2.1≤n then
    {z | sourceWholeTransitionSlice p q (a+1) k truth Ac Bc S W hbij Tfilter cP Fz cz Vk s_init hI (rg i.down.1) (wg i.down.1)
      χ Zprior δlyap (Lstar i.down.1) (ζ i.down.1) n j z} else ∅
  let Cevent : I→ℕ→ℕ→Set (Ω×(ℕ→ℝ)):=fun i n j=>{z | ∀l : ℕ,‖WithLp.toLp 2 (coordinateVector
    (canonicalError p q (a+1) k truth (Paper002.closedRun p q truth s_init (fun t=>rg i.down.1 t z)
      (fun t=>wg i.down.1 t z) (n+(p+(q+1))+j+l)).1.1 Ac Bc S W hbij))‖<δ i.down.1}
  let t : I→ℕ→(Ω×(ℕ→ℝ))→ℕ:=fun i n z=>if cutoff i.down.1 i.down.2.1≤n then
    Nat.ceil (((Paper002.closedInput p q (Paper002.closedRun p q truth s_init
      (fun j=>rg i.down.1 j z) (fun j=>wg i.down.1 j z) n) (rg i.down.1 n z))^2/
      (Real.log (Real.exp 1+(n:ℝ)))^((p+(q+1))-1))*(Real.log (Real.exp 1+(n:ℝ)))^(2*((p+(q+1))-1))) else 0
  let ell:=fun (ab : ℕ×ℕ) (n j : ℕ) (z : Ω×(ℕ→ℝ))=>smallestEigenvalue (show 0<(a+1)+(k+1) by omega)
    (Γᵀ*(Paper002.closedRun p q truth s_init (fun t=>rg ab t z) (fun t=>wg ab t z) (n+(p+(q+1))+j)).1.2*Γ)
    (actual_rectangular_information_hermitian p q ((a+1)+(k+1)) truth Γ s_init hI
      (fun t=>rg ab t z) (fun t=>wg ab t z) (n+(p+(q+1))+j))
  have hCfull (i : I) (n j : ℕ) : MeasurableSet (Cevent i n j) ∧
      ∀ᵐz∂μc,sourceTerminalData p q (a+1) k truth Γ Ac Bc Tfilter cP Fz cz Vk s_init
        (rg i.down.1) (wg i.down.1) (fun t _=>χ t) Zprior (ell i.down.1 n j) (Lstar i.down.1) (ζ i.down.1) n j z→
        (1/2:ℝ)≤μc[(Cevent i n j).indicator (fun _=>(1:ℝ))|H (n+(p+(q+1))+j)] z:=by
    have htime : (n+j)+(p+(q+1))=n+(p+(q+1))+j:=by omega
    have hrun:=source_closed_run_adapted H p q truth (fun _=>s_init) measurable_const (rg i.down.1) (wg i.down.1)
      (hAux i.down.1).1 (hAux i.down.1).2.2.1 (n+(p+(q+1))+j)
    have hM : Measurable[H (n+(p+(q+1))+j)] (fun z=>Γᵀ*(Paper002.closedRun p q truth s_init
        (fun t=>rg i.down.1 t z) (fun t=>wg i.down.1 t z) (n+(p+(q+1))+j)).1.2*Γ):=
      @fixed_congruence_measurable (Ω×(ℕ→ℝ)) (H (n+(p+(q+1))+j)) _ _ Γ _ hrun.fst.snd
    have helm : Measurable[H (n+(p+(q+1))+j)] (ell i.down.1 n j):=
      @GramCov.FirCooling.smallest_eigenvalue_measurable (Ω×(ℕ→ℝ)) (H (n+(p+(q+1))+j)) _ (by omega) _ hM _
    have hh:=hCap i.down.1 Vk (n+j) 0 (ell i.down.1 n j) (by simpa only [htime] using helm)
      (hTropp ((n+j)+(p+(q+1))+0))
    simpa only [sourceTerminalData,Cevent,htime,Nat.add_zero,zero_add] using hh
  have hDmeas' (i : I) : MeasurableSet[⨆n,F n] (Dcells i):=hDmeas i.down
  have hDmoment (i : I) (ω : Ω) (hω : ω∈Dcells i) : ω∈momentLocalization μ F w s i.down.1.2:=
    (hDlocal i.down ω hω).2
  have hcover' : ∀ᵐω∂μ,∃i : I,ω∈Dcells i:=by
    filter_upwards [hcover] with ω hω
    obtain ⟨i,hi⟩:=hω
    exact ⟨ULift.up i,hi⟩
  have hGmeas' (i : I) (n : ℕ) : MeasurableSet[H (n+(p+(q+1)))] (G i n):=by
    dsimp only [G]
    split_ifs with hn
    · exact (hGmeas i.down n).preimage measurable_fst
    · exact @MeasurableSet.empty (Ω×(ℕ→ℝ)) (H (n+(p+(q+1))))
  have hTmeas (i : I) (n j : ℕ) : MeasurableSet[H (n+(p+(q+1))+j)] (T i n j):=by
    dsimp only [T]
    split_ifs with hn
    · exact (hTerminal i.down.1 i.down.2.1 n hn).1 j
    · exact @MeasurableSet.empty (Ω×(ℕ→ℝ)) (H (n+(p+(q+1))+j))
  have hCmeas (i : I) (n j : ℕ) : MeasurableSet (Cevent i n j):=(hCfull i n j).1
  have htm (i : I) (n : ℕ) : Measurable[H (n+(p+(q+1)))] (t i n):=by
    dsimp only [t]
    split_ifs with hn
    · exact (hTerminal i.down.1 i.down.2.1 n hn).2.1
    · exact measurable_const
  have hpG (i : I) (n : ℕ) : ∀ᵐz∂μc,z.1∈A i n→(17/24:ℝ)≤μc[(G i n).indicator (fun _=>(1:ℝ))|H n] z:=by
    by_cases hn : cutoff i.down.1 i.down.2.1≤n
    · have hh:=source_product_first_stage_probability μ F σ (Abase i.down n) (GGbase i.down n) n (n+(p+(q+1)))
        (hGmeas i.down n) (17/24) (hpGbase i.down n)
      simpa only [A,G,if_pos hn] using hh.2
    · filter_upwards [] with z hz
      have hf : False:=by simpa only [A,if_neg hn,Set.mem_empty_iff_false] using hz
      exact hf.elim
  have hpT (i : I) (n : ℕ) : ∀ᵐz∂μc,z∈G i n→(7/8:ℝ)≤μc[({x|x∈T i n (t i n x)}).indicator (fun _=>(1:ℝ))|H (n+(p+(q+1)))] z:=by
    by_cases hn : cutoff i.down.1 i.down.2.1≤n
    · filter_upwards [(hTerminal i.down.1 i.down.2.1 n hn).2.2] with z hz hg
      have hg' : z∈Prod.fst ⁻¹' GGbase i.down n:=by simpa only [G,if_pos hn] using hg
      have hd:=source_product_actual_good_entry_data μ F p q (a+1) k truth P Γ Ac Bc Tfilter cP Fz cz s_init r w s
        i.down.1.1 i.down.1.2 (RawG n) χ C ρ γ γ₁ Zprior (1/((i.down.2.1:ℝ)+1)) ((i.down.2.1:ℝ)+1) (eps i.down.1 i.down.2.1) n z hg'
      simpa only [T,t,if_pos hn,Set.mem_setOf_eq,sourceWholeTransitionSuccess] using hz hd.1 hd.2
    · filter_upwards [] with z hz
      have hf : False:=by simpa only [G,if_neg hn,Set.mem_empty_iff_false] using hz
      exact hf.elim
  have hpC (i : I) (n j : ℕ) : ∀ᵐz∂μc,z∈T i n j→(1/2:ℝ)≤μc[(Cevent i n j).indicator (fun _=>(1:ℝ))|H (n+(p+(q+1))+j)] z:=by
    by_cases hn : cutoff i.down.1 i.down.2.1≤n
    · filter_upwards [(hCfull i n j).2] with z hz hg
      have hh : sourceWholeTransitionSlice p q (a+1) k truth Ac Bc S W hbij Tfilter cP Fz cz Vk s_init hI
          (rg i.down.1) (wg i.down.1) χ Zprior δlyap (Lstar i.down.1) (ζ i.down.1) n j z:=by
        simpa only [T,if_pos hn,Set.mem_setOf_eq] using hg
      exact hz hh.2
    · filter_upwards [] with z hz
      have hf : False:=by simpa only [T,if_neg hn,Set.mem_empty_iff_false] using hz
      exact hf.elim
  have hcapture (i : I) (n : ℕ) : ∀ᵐz∂μc,z.1∈Dcells i→z∈G i n∩{x|x∈T i n (t i n x)∩Cevent i n (t i n x)}→
      ∀j,‖WithLp.toLp 2 (coordinateVector (canonicalError p q (a+1) k truth
        (Paper002.closedRun p q truth s_init (fun l=>r l z.1)
          (fun l=>continuedNoise μ F w s 0 (ENNReal.ofReal (i.down.1.2:ℝ)) l z)
          (n+(p+(q+1))+t i n z+j)).1.1 Ac Bc S W hbij))‖≤δtarget:=by
    filter_upwards [] with z hz he j
    have hrefcell:=(hDlocal i.down z.1 hz).1
    have hrf : (fun l=>rg i.down.1 l z)=(fun l=>r l z.1):=funext (fun l=>bounded_reference_agrees (i.down.1.1:ℝ) (r l) z.1 (hrefcell l))
    have hh:=he.2.2 j
    change ‖WithLp.toLp 2 (coordinateVector (canonicalError p q (a+1) k truth
      (Paper002.closedRun p q truth s_init (fun l=>rg i.down.1 l z) (fun l=>wg i.down.1 l z)
        (n+(p+(q+1))+t i n z+j)).1.1 Ac Bc S W hbij))‖<δ i.down.1 at hh
    rw [hrf] at hh
    exact hh.le.trans (hδle i.down.1)
  have hlate' (i : I) : ∀ᵐω∂μ,ω∈Dcells i→∀ᶠn in atTop,ω∈sourceBurstEligible p q truth s_init r w γ₁ n→ω∈A i n:=by
    filter_upwards [hlate i.down] with ω hω hDω
    filter_upwards [hω hDω,eventually_ge_atTop (cutoff i.down.1 i.down.2.1)] with n hn hnc he
    simpa only [A,if_pos hnc] using hn he
  have hp9_32 (i : I) (n : ℕ) : ∀ᵐz∂μc,z.1∈A i n→(9/32:ℝ)≤
      μc[(G i n∩{x|x∈T i n (t i n x)∩Cevent i n (t i n x)}).indicator (fun _=>(1:ℝ))|H n] z:=by
    exact (localized_random_terminal_nine_thirty_two_probability (H n) (H (n+(p+(q+1))))
      (fun j=>H (n+(p+(q+1))+j)) μc (H.mono (Nat.le_add_right n _))
      (fun j=>H.mono (Nat.le_add_right _ j)) (fun j=>H.le _) (Prod.fst ⁻¹' A i n) (G i n) (hGmeas' i n)
      (T i n) (Cevent i n) (hTmeas i n) (hCmeas i n) (t i n) (htm i n) (hpG i n) (hpT i n) (hpC i n)).2
  have hpTold (i : I) (n : ℕ) : ∀ᵐz∂μc,z∈G i n→(3/4:ℝ)≤
      μc[({x|x∈T i n (t i n x)}).indicator (fun _=>(1:ℝ))|H (n+(p+(q+1)))] z:=by
    filter_upwards [hpT i n] with z hz hg
    exact (by norm_num : (3/4:ℝ)≤7/8).trans (hz hg)
  exact hGlobal μ r w hr hw σ s ν γ₁ href hhigh s_init hI (fun i : I=>i.down.1.2) Dcells hDmeas' hDmoment hcover'
    (fun (_ : I) n=>n+(p+(q+1))) (fun _ n=>Nat.le_add_right n _) (fun (_ : I) (_ : ℕ)=>0)
    A G hGmeas' T Cevent hTmeas hCmeas t htm hpG hpTold hpC hcapture hlate' hσ hν hvar hmean hdefined
    (hγ.trans hγγ₁') hγ₁
end GramCov.GlobalActual
