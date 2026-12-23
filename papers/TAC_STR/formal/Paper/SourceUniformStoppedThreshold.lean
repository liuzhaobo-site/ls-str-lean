import Paper.SourceNoiseThreshold
import Paper.SourceStoppedEnergy

set_option autoImplicit false
set_option maxHeartbeats 7000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Paper002 Paper002.Moment Set GramCov.SourceWeak GramCov.FrozenDerivative GramCov.GrowthState
open scoped BigOperators ProbabilityTheory ENNReal MatrixOrder
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking Paper002.Moment.BurstWindow
theorem source_joint_noise_uniform_threshold_event (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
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
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) (γ Y κ c C : ℝ) (hγ : γ<1) (hY : 0≤Y)
    (hκ : 0<κ) (hc : 0<c) (hC : 0≤C) :
    let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
    ∃δ ρbase : ℝ,0<δ ∧ 0<ρbase ∧ ρbase<1 ∧
      ∀ρ : ℝ,ρbase≤ρ→ρ<1→∃Ctotal : ℝ,0≤Ctotal ∧
      ∀ν : ℝ,0<ν→
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (F : Filtration ℕ mΩ) (s₀ : Ω→Paper002.ClosedState p q)
        (r w : ℕ→Ω→ℝ) (H L D0 : Ω→ℝ),
      Measurable[F 0] s₀→(∀ω,(s₀ ω).1.2.PosDef)→
      (∀j,Measurable[F 0] (r j))→(∀j ω,|r j ω|≤Y)→
      (∀j,Measurable[F (j+1)] (w j))→
      (∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)→
      Measurable[F 0] H→Measurable[F 0] L→Measurable[F 0] D0→
      (∀ω,1≤L ω)→(∀ω,L ω≤H ω)→(∀ω,D0 ω≤L ω)→
      let state:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let e:=fun j ω=>canonicalError p q m k truth (state j ω).1.1 Ac Bc S W hbij
      let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
      let M:=fun j ω=>Γᵀ*(state j ω).1.2*Γ
      let φ:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
      let B:=fun j ω=>referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j
      let η:=fun j ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j-
        Paper002.closedPhi p q (fixedStateRun p q truth (state j ω).1.1 (fun i=>r i ω) (fun i=>w i ω) j) (r j ω))
      let ψ:=fun j ω=>coordinateSquare (η j ω)
      let g:=fun j ω=>coordinateSquare (coordinateScaling (e j ω)*ᵥactualGain (A0 ω) (fun i=>φ i ω) j)
      let keep:=sourceAdmissible e (fun j ω=>Paper002.closedGain p q (state j ω)) B M D0 H δ c C
      (∀ω x,L ω*coordinateSquare x≤x ⬝ᵥ(A0 ω*ᵥx))→
      let fW:=fun j ω=>retainedGainWeight L γ ψ g keep j ω*(w j ω)^2
      let fU:=fun j ω=>coordinateSquare (w j ω • actualGain (A0 ω) (fun i=>φ i ω) j)
      ∃G : Set Ω,MeasurableSet G ∧
        ((fun ω=>1-(κ*((m+(k+1):ℕ):ℝ)/L ω+Ctotal*(L ω)^(γ-1))/ν)≤ᵐ[μ]
          μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
        (∀ω∈G,∀N : ℕ,(∑j∈Finset.range N,fU j ω)≤ν ∧ (∑j∈Finset.range N,fW j ω)≤ν) ∧
        (∀ᵐω∂μ,Summable (fun j=>fU j ω) ∧ Summable (fun j=>fW j ω)) := by
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
  obtain ⟨δ,ρbase,hδ,hρbase,hρbase1,hn⟩:=source_admissible_weighted_noise p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW γ Y κ c C hγ hY hκ hc hC
  refine ⟨δ,ρbase,hδ,hρbase,hρbase1,?_⟩
  intro ρ hρbaseρ hρ1
  obtain ⟨Ct,hCt,hweighted⟩:=hn ρ hρbaseρ hρ1
  refine ⟨Ct,hCt,?_⟩
  intro ν hν Ω mΩ μ _ F s₀ r w H L D0 hs hI hr hrb hw hvar hH hL hD hL1 hHL hDL
  let state:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let e:=fun j ω=>canonicalError p q m k truth (state j ω).1.1 Ac Bc S W hbij
  let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
  let M:=fun j ω=>Γᵀ*(state j ω).1.2*Γ
  let φ:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
  let B:=fun j ω=>referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j
  let η:=fun j ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j-
    Paper002.closedPhi p q (fixedStateRun p q truth (state j ω).1.1 (fun i=>r i ω) (fun i=>w i ω) j) (r j ω))
  let ψ:=fun j ω=>coordinateSquare (η j ω)
  let g:=fun j ω=>coordinateSquare (coordinateScaling (e j ω)*ᵥactualGain (A0 ω) (fun i=>φ i ω) j)
  let gain:=fun j ω=>Paper002.closedGain p q (state j ω)
  let keep:=sourceAdmissible e gain B M D0 H δ c C
  intro hprior
  let fU:=fun j ω=>coordinateSquare (w j ω • actualGain (A0 ω) (fun i=>φ i ω) j)
  let fW:=fun j ω=>retainedGainWeight L γ ψ g keep j ω*(w j ω)^2
  have hW:=hweighted μ F s₀ r w H L D0 hs hI hr hrb hw hvar hH hL hD hL1 hHL hDL hprior
  have hU:=source_closed_ordinary_noise μ F p q m k truth Ac Bc S W hbij s₀ hs hI r w hr hw L hL hL1 κ hκ hvar hprior
  have hAm : Measurable[F 0] A0:=@fixed_congruence_measurable Ω (F 0) _ _ Γ _ hs.fst.snd
  have hφm (j : ℕ) : Measurable[F j] (φ j):=source_coordinate_regressor_adapted F p q _ truth Γ s₀ hs r w hr hw j
  have hfU (j : ℕ) : Measurable (fU j) := by
    simpa only [fU,coordinate_square_euclidean] using (euclidean_norm_measurable _
      (((hw j).mono (F.le (j+1)) le_rfl).smul
        ((actual_gain_predictable F A0 φ hAm hφm j).mono (F.le j) le_rfl))).pow_const 2
  have hfW (j : ℕ) : Measurable (fW j):=
    (source_retained_noise_summand_measurable F p q m k truth Ac Bc S W hbij s₀ hs r w hr hw
      H L D0 hH hL hD δ c C γ j).mono (F.le (j+1)) le_rfl
  have hUp : μ[({ω | ∃N : ℕ,ν<(∑j∈Finset.range N,fU j ω)}).indicator (fun _=>(1:ℝ))|F 0]≤ᵐ[μ]
      fun ω=>(κ*((m+(k+1):ℕ):ℝ)/L ω)/ν:=by
    exact hU.2.2.2 ν hν
  have hWp : μ[({ω | ∃N : ℕ,ν<(∑j∈Finset.range N,fW j ω)}).indicator (fun _=>(1:ℝ))|F 0]≤ᵐ[μ]
      fun ω=>(Ct*(L ω)^(γ-1))/ν:=by
    exact hW.2.2.2 ν hν
  obtain ⟨G,hG,hp,hprefix⟩:=two_noise_prefix_threshold_event μ (F 0) (F.le 0) ν fU fW
    (fun ω=>(κ*((m+(k+1):ℕ):ℝ)/L ω)/ν) (fun ω=>(Ct*(L ω)^(γ-1))/ν) hfU hfW hUp hWp
  refine ⟨G,hG,?_,hprefix,?_⟩
  · simpa only [add_div] using hp
  · filter_upwards [hU.1,hW.1] with ω hu hw
    exact ⟨hu,hw⟩


theorem source_stopped_tracking_uniform_threshold_probability (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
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
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) (Y : ℝ) (hY : 0≤Y) (γ κ c Cparam Closs Aenv : ℝ)
    (hγ : γ<1) (hκ : 0<κ) (hc : 0<c) (hCp : 0≤Cparam) (hCl : 0≤Closs) (hAe : 0≤Aenv) :
    let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    ∃δ δtest Cη Cε E ρ Ct : ℝ,0<δ ∧ 0<δtest ∧ δ≤δtest ∧ 0≤Cη ∧ 0≤Cε ∧ 0≤E ∧ 0<ρ ∧ ρ<1 ∧ 0≤Ct ∧
      ∀ν : ℝ,0<ν→
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (F : Filtration ℕ mΩ) (s₀ : Ω→Paper002.ClosedState p q)
        (r w : ℕ→Ω→ℝ) (H L D0 : Ω→ℝ),
      Measurable[F 0] s₀→(∀ω,(s₀ ω).1.2.PosDef)→
      (∀j,Measurable[F 0] (r j))→(∀j ω,|r j ω|≤Y)→
      (∀j,Measurable[F (j+1)] (w j))→
      (∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)→
      Measurable[F 0] H→Measurable[F 0] L→Measurable[F 0] D0→
      (∀ω,1≤L ω)→(∀ω,L ω≤H ω)→(∀ω,0≤D0 ω)→(∀ω,D0 ω≤L ω)→
      let state:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let e:=fun j ω=>canonicalError p q m k truth (state j ω).1.1 Ac Bc S W hbij
      let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
      let M:=fun j ω=>Γᵀ*(state j ω).1.2*Γ
      let φ:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
      let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
      let hh:=fun j ω=>Paper002.leverage (Paper002.information (A0 ω) (fun i=>φ i ω) j) (φ j ω)
      let ε:=fun j ω=>Paper002.closedResidual p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let η:=fun j ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j-
        Paper002.closedPhi p q (fixedStateRun p q truth (state j ω).1.1 (fun i=>r i ω) (fun i=>w i ω) j) (r j ω))
      let g:=fun j ω=>coordinateSquare (coordinateScaling (e j ω)*ᵥactualGain (A0 ω) (fun i=>φ i ω) j)
      let keep:=sourceAdmissible e (fun j ω=>Paper002.closedGain p q (state j ω))
        (fun j ω=>referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j) M D0 H δtest c Cparam
      let fU:=fun j ω=>coordinateSquare (w j ω • actualGain (A0 ω) (fun i=>φ i ω) j)
      let fW:=fun j ω=>retainedGainWeight L γ (fun j ω=>coordinateSquare (η j ω)) g keep j ω*(w j ω)^2
      let v:=fun j ω=>noiseEnvelope ρ w j ω
      let B:=fun ω=>((Cparam/c)*Aenv*(D0 ω+1)*(1+1/(1-γ)))*(L ω)^(γ-1)
      let Rw:=fun ω=>((c+Cparam)/c^2)*Aenv*Closs*(D0 ω+1)*(1+1/((1-γ)/2))*
        (1+(2:ℝ)^((1-γ)/2)*(1-γ)*(1+1/((1-γ)-(1-γ)/2)))*(L ω)^(γ-1)
      let Rupper:=fun ω=>2*Cη*(‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2+
        2*ν+2*(Cε*(E+B ω)*((m+(k+1):ℕ):ℝ)/L ω)+2*Aenv*ν+2*Rw ω)
      (∀ω x,L ω*coordinateSquare x≤x ⬝ᵥ(A0 ω*ᵥx))→
      ∃G : Set Ω,MeasurableSet G ∧
        ((fun ω=>1-(κ*((m+(k+1):ℕ):ℝ)/L ω+Ct*(L ω)^(γ-1))/ν)≤ᵐ[μ]
          μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
        (∀ω∈G,∀N : ℕ,(∑j∈Finset.range N,fU j ω)≤ν ∧ (∑j∈Finset.range N,fW j ω)≤ν) ∧
        (∀ᵐω∂μ,Summable (fun j=>fU j ω) ∧ Summable (fun j=>fW j ω)) ∧
        ∀ᵐω∂μ,ω∈G→∀N : ℕ,
          (∀j<N,‖e j ω‖≤δ)→(∀j<N,Paper002.closedGain p q (state j ω)≠0)→
          (∀j<N,coordinateVector (e j ω) ⬝ᵥ(M j ω*ᵥcoordinateVector (e j ω))≤Cparam*(D0 ω+Real.log (1+(j:ℝ)/H ω)))→
          (∀j<N,∀x : Vec (m+(k+1)),c*(x ⬝ᵥ(referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))→
          (∀j<N,(v j ω)^2≤Aenv*(L ω+(j:ℝ))^γ)→
          (∀j≤N-1,(∑i∈Finset.range j,(ε i ω)^2/(1+hh i ω))≤Closs*(D0 ω+Real.log (1+(j:ℝ)/H ω)))→
          Rupper ω≤L ω→4*Cη*(Cε*E*((m+(k+1):ℕ):ℝ))≤L ω→
          ∀T≤N,(∑j∈Finset.range T,coordinateSquare (η j ω))≤Rupper ω := by
  dsimp only
  let hbij:=actual_parameter_map_bijective p q m k Ac Bc hcop hAc hBc hA hB htight hsize S hS W hW
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  obtain ⟨δe,Cη,Cε,E,ρe,hδe,hCη,hCε,hE,hρe,hρe1,he⟩:=source_actual_stopped_energy p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW Y hY
  obtain ⟨δn,ρn,hδn,hρn,hρn1,hn⟩:=source_joint_noise_uniform_threshold_event p q m k truth D Ac Bc
    hmodelA hmodelB hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW γ Y κ c Cparam hγ hY hκ hc hCp
  let ρ:=max ρe ρn
  have hρ : 0<ρ:=hρe.trans_le (le_max_left _ _)
  have hρ1 : ρ<1:=max_lt hρe1 hρn1
  obtain ⟨Ct,hCt,hnoise⟩:=hn ρ (le_max_right _ _) hρ1
  refine ⟨min δe δn,δn,Cη,Cε,E,ρ,Ct,lt_min hδe hδn,hδn,min_le_right _ _,hCη,hCε,hE,hρ,hρ1,hCt,?_⟩
  intro ν hν Ω mΩ μ _ F s₀ r w H L D0 hs hI hr hrb hw hvar hH hL hD hL1 hHL hD0 hDL hprior
  let state:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let e:=fun j ω=>canonicalError p q m k truth (state j ω).1.1 Ac Bc S W hbij
  let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
  let M:=fun j ω=>Γᵀ*(state j ω).1.2*Γ
  let φ:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 j) (r j ω)
  let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
  let K:=fun j ω=>actualGain (A0 ω) (fun i=>φ i ω) j
  let η:=fun j ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j-
    Paper002.closedPhi p q (fixedStateRun p q truth (state j ω).1.1 (fun i=>r i ω) (fun i=>w i ω) j) (r j ω))
  let ψ:=fun j ω=>coordinateSquare (η j ω)
  let g:=fun j ω=>coordinateSquare (coordinateScaling (e j ω)*ᵥK j ω)
  let keep:=sourceAdmissible e (fun j ω=>Paper002.closedGain p q (state j ω))
    (fun j ω=>referenceEnvelope (A0 ω) P (fun i=>rr i ω) (H ω) j) M D0 H δn c Cparam
  let fU:=fun j ω=>coordinateSquare (w j ω • K j ω)
  let fW:=fun j ω=>retainedGainWeight L γ ψ g keep j ω*(w j ω)^2
  let Utotal:=fun ω=>∑'j,fU j ω
  let Wtotal:=fun ω=>∑'j,fW j ω
  let B:=fun ω=>((Cparam/c)*Aenv*(D0 ω+1)*(1+1/(1-γ)))*(L ω)^(γ-1)
  let Rw:=fun ω=>((c+Cparam)/c^2)*Aenv*Closs*(D0 ω+1)*(1+1/((1-γ)/2))*
    (1+(2:ℝ)^((1-γ)/2)*(1-γ)*(1+1/((1-γ)-(1-γ)/2)))*(L ω)^(γ-1)
  let Rupper:=fun ω=>2*Cη*(‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2+
    2*ν+2*(Cε*(E+B ω)*((m+(k+1):ℕ):ℝ)/L ω)+2*Aenv*ν+2*Rw ω)
  obtain ⟨G,hG,hp,hprefix,hsum⟩:=hnoise ν hν μ F s₀ r w H L D0 hs hI hr hrb hw hvar hH hL hD hL1 hHL hDL hprior
  refine ⟨G,hG,hp,hprefix,hsum,?_⟩
  filter_upwards [hsum] with ω hsums
  intro hω N hsmall hgain henergy hstop henv hloss hRU hlarge
  have hUt : Utotal ω≤ν:=hsums.1.tsum_le_of_sum_range_le (fun N=>(hprefix ω hω N).1)
  have hWt : Wtotal ω≤ν:=hsums.2.tsum_le_of_sum_range_le (fun N=>(hprefix ω hω N).2)
  let Rnoise:=2*Cη*(‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2+
    2*Utotal ω+2*(Cε*(E+B ω)*((m+(k+1):ℕ):ℝ)/L ω)+2*(Aenv*Wtotal ω)+2*Rw ω)
  have hRnoise : Rnoise≤Rupper ω := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hCη)
    dsimp only [Rnoise,Rupper]
    have hAW:=mul_le_mul_of_nonneg_left hWt hAe
    nlinarith only [hUt,hAW]
  have hactual:=he (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N (L ω) (H ω) (D0 ω)
    Cparam Closs c Aenv γ δn ρ (hI ω) (hL1 ω) (hHL ω) (hD0 ω) (hDL ω)
    hCp hCl hc hAe hγ (le_max_left _ _) (fun j=>hrb j ω) (hprior ω)
    hsmall hgain henergy hstop henv hloss hsums.1 hsums.2 (hRnoise.trans hRU) hlarge
  intro T hTN
  exact (hactual.1 T hTN).trans hRnoise

end GramCov.LocalEnergy
