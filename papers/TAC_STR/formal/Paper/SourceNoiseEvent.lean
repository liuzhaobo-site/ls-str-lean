import Paper.ConditionalNoiseEvents
import Paper.SourceRetainedMeasurable
import Paper.SourceOrdinaryNoise

set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking Paper002.Moment.BurstWindow
open scoped BigOperators ENNReal ProbabilityTheory MatrixOrder
namespace GramCov.LocalEnergy

theorem source_joint_noise_good_event (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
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
        ((fun ω=>1-(κ*((m+(k+1):ℕ):ℝ)/L ω+Ctotal*(L ω)^(γ-1)))≤ᵐ[μ]
          μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
        (∀ω∈G,∀N : ℕ,(∑j∈Finset.range N,fU j ω)≤1 ∧ (∑j∈Finset.range N,fW j ω)≤1) ∧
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
  intro Ω mΩ μ _ F s₀ r w H L D0 hs hI hr hrb hw hvar hH hL hD hL1 hHL hDL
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
  have hUp : μ[({ω | ∃N : ℕ,1<(∑j∈Finset.range N,fU j ω)}).indicator (fun _=>(1:ℝ))|F 0]≤ᵐ[μ]
      fun ω=>κ*((m+(k+1):ℕ):ℝ)/L ω:=by
    simpa only [div_one] using hU.2.2.2 1 zero_lt_one
  have hWp : μ[({ω | ∃N : ℕ,1<(∑j∈Finset.range N,fW j ω)}).indicator (fun _=>(1:ℝ))|F 0]≤ᵐ[μ]
      fun ω=>Ct*(L ω)^(γ-1):=by
    simpa only [div_one] using hW.2.2.2 1 zero_lt_one
  obtain ⟨G,hG,hp,hprefix⟩:=two_noise_prefix_good_event μ (F 0) (F.le 0) fU fW
    (fun ω=>κ*((m+(k+1):ℕ):ℝ)/L ω) (fun ω=>Ct*(L ω)^(γ-1)) hfU hfW hUp hWp
  refine ⟨G,hG,hp,hprefix,?_⟩
  filter_upwards [hU.1,hW.1] with ω hu hw
  exact ⟨hu,hw⟩

end GramCov.LocalEnergy
