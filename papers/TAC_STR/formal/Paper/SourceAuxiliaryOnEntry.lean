import Paper.SourceAuxiliaryApplication
import Paper.SourceEntryData
set_option autoImplicit false
set_option maxHeartbeats 8500000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking GramCov.LocalEnergy
open Paper002 Paper002.Moment Paper002.Moment.BurstWindow
open scoped BigOperators Topology ENNReal ProbabilityTheory MatrixOrder Classical
namespace GramCov.AuxiliaryScore
theorem source_actual_auxiliary_log_on_entry {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p q r k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (hdegree : Bc.natDegree<r+1)
    (hmin : ∀z : ℂ,‖z‖≤1→(Bc.map Complex.ofRealHom).eval z≠0)
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (S : (Fin (r+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat (r+1)) (hW : IsUnit W)
    (hbij : Function.Bijective (actualParameterMap p (q+1) (r+1) k Ac Bc S W))
    (s v K Y η : ℝ) (hs : 2<s) (hs4 : s≤4) (hv : 0<v) (hK : 0≤K) (hY : 0≤Y) (hη : 0<η) :
    let Γ:=sourceCoordinateMatrix p q (r+1) k Ac Bc S W
    let E:=strongEmbedding (r+1) (k+1)
    let b:=Polynomial.toFn (r+1) Bc
    let F:=GramCov.CanonicalNoise.conjugateState (-W) (GramCov.CanonicalNoise.companionMatrix b)
    let c:=(-W)*ᵥGramCov.CanonicalNoise.inputImpulse b
    ∃cstar Rstar : ℝ,0<cstar ∧ 0≤Rstar ∧
      ∀(fil : Filtration ℕ mΩ) (s₀ : Ω→Paper002.ClosedState p q)
        (ref w : ℕ→Ω→ℝ) (Entry : Set Ω),
      MeasurableSet[fil 0] Entry→
      Measurable[fil 0] s₀→(∀ω∈Entry,(s₀ ω).1.2.PosDef)→
      (∀j,Measurable[fil 0] (ref j))→(∀j ω,ω∈Entry→|ref j ω|≤Y)→
      (∀j,Measurable[fil (j+1)] (w j))→
      (∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)→
      (∀j,μ[(fun ω=>(w j ω)^2)|fil j]=ᵐ[μ]fun _=>v)→
      (∀j,positiveConditionalMoment (fil j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
      let M₀:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
      let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q
        (fixedStateRun p q truth truth (fun i=>ref i ω) 0 j) (ref j ω)
      (∀ω∈Entry,∀x,‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M₀ ω*ᵥx))→
      MeasurableSet {ω|ω∈Entry ∧ ∃T : ℕ,(∑t∈Finset.range T,
        ‖WithLp.toLp 2 (projectedAuxiliaryScore E F c M₀ w rr t ω)‖^2)<
        cstar*Real.log (1+(T:ℝ)/(1+‖GramCov.euclideanOperator (M₀ ω)‖))-Rstar} ∧
      μ[({ω|ω∈Entry ∧ ∃T : ℕ,(∑t∈Finset.range T,
        ‖WithLp.toLp 2 (projectedAuxiliaryScore E F c M₀ w rr t ω)‖^2)<
        cstar*Real.log (1+(T:ℝ)/(1+‖GramCov.euclideanOperator (M₀ ω)‖))-Rstar}).indicator
        (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>η := by
  dsimp only
  classical
  let Γ:=sourceCoordinateMatrix p q (r+1) k Ac Bc S W
  let E:=strongEmbedding (r+1) (k+1)
  let b:=Polynomial.toFn (r+1) Bc
  let F:=GramCov.CanonicalNoise.conjugateState (-W) (GramCov.CanonicalNoise.companionMatrix b)
  let c:=(-W)*ᵥGramCov.CanonicalNoise.inputImpulse b
  obtain ⟨cstar,Rstar,hcs,hRs,happly⟩:=source_actual_auxiliary_log_probability μ p q r k truth
    Ac Bc hdegree hmin hB S W hW hbij s v K Y η hs hs4 hv hK hY hη
  refine ⟨cstar,Rstar,hcs,hRs,?_⟩
  intro fil s₀ ref w Entry hEntry hs₀ hI href hrefb hw hmean hvar hhigh
  let M₀:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
  let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q
    (fixedStateRun p q truth truth (fun i=>ref i ω) 0 j) (ref j ω)
  intro hprior
  have hMm : Measurable[fil 0] M₀:=@fixed_congruence_measurable Ω (fil 0) _ _ Γ _ hs₀.fst.snd
  have hrrm (j : ℕ) : Measurable[fil 0] (rr j):=by
    have hstate:=@fixed_state_run_measurable Ω (fil 0) p q truth (fun _=>truth) ref
      (fun _ _=>0) measurable_const j (fun i _=>href i) (fun _ _=>measurable_const)
    exact @fixed_matrix_mulVec_measurable Ω (fil 0) _ _ Γᵀ _
      (@Paper002.measurable_closed_phi Ω (fil 0) p q _ _ hstate (href j))
  have hpriorC (ω : Ω) (he : ω∈Entry) (x : Vec ((r+1)+(k+1))) :
      (1:ℝ)*coordinateSquare x≤x ⬝ᵥ(M₀ ω*ᵥx):=by
    simpa only [one_mul,coordinate_square_euclidean] using hprior ω he x
  obtain ⟨dummy,hsp,hrp,hHp,hLp,hIp,hrpb,hKL,hHL,hpriorp,heq⟩:=
    GramCov.Nonexit.source_entry_patch_data fil p q (r+1) k truth Ac Bc S W hbij 1 Y le_rfl hY
      Entry hEntry s₀ ref (fun _=>1) (fun _=>1) hs₀ href measurable_const measurable_const
      hI hrefb (fun _ _=>le_rfl) (fun _ _=>le_rfl) hpriorC
  let sp:=Entry.piecewise s₀ (fun _=>dummy)
  let rp:=fun j=>Entry.piecewise (ref j) (fun _=>0)
  let Mp:=fun ω=>Γᵀ*(sp ω).1.2*Γ
  let rrp:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q
    (fixedStateRun p q truth truth (fun i=>rp i ω) 0 j) (rp j ω)
  have hpriorp' (ω : Ω) (x : Vec ((r+1)+(k+1))) : ‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(Mp ω*ᵥx):=by
    have hh:=hpriorp ω x
    have hones : Entry.piecewise (fun _ : Ω=>(1:ℝ)) (fun _=>1) ω=1:=by simp only [Set.piecewise_same]
    rw [hones,one_mul] at hh
    simpa only [coordinate_square_euclidean] using hh
  have hp:=happly fil sp rp w hsp hIp hrp hrpb hw hmean hvar hhigh hpriorp'
  let Bad:= {ω|ω∈Entry ∧ ∃T : ℕ,(∑t∈Finset.range T,
    ‖WithLp.toLp 2 (projectedAuxiliaryScore E F c M₀ w rr t ω)‖^2)<
    cstar*Real.log (1+(T:ℝ)/(1+‖euclideanOperator (M₀ ω)‖))-Rstar}
  let Badp:= {ω|∃T : ℕ,(∑t∈Finset.range T,
    ‖WithLp.toLp 2 (projectedAuxiliaryScore E F c Mp w rrp t ω)‖^2)<
    cstar*Real.log (1+(T:ℝ)/(1+‖euclideanOperator (Mp ω)‖))-Rstar}
  have hmBeta (t : ℕ) : Measurable (projectedAuxiliaryScore E F c M₀ w rr t):=
    (projected_auxiliary_score_measurable fil E F c M₀ hMm rr hrrm w hw t).mono (fil.le t) le_rfl
  have hBad : MeasurableSet Bad:=((fil.le 0) _ hEntry).inter
    (auxiliary_energy_failure_measurable _ hmBeta _
      ((initial_prior_clock_measurable (fil 0) M₀ hMm).mono (fil.le 0) le_rfl) cstar Rstar)
  have hMpm : Measurable[fil 0] Mp:=@fixed_congruence_measurable Ω (fil 0) _ _ Γ _ hsp.fst.snd
  have hrrpm (j : ℕ) : Measurable[fil 0] (rrp j):=by
    have hstate:=@fixed_state_run_measurable Ω (fil 0) p q truth (fun _=>truth) rp
      (fun _ _=>0) measurable_const j (fun i _=>hrp i) (fun _ _=>measurable_const)
    exact @fixed_matrix_mulVec_measurable Ω (fil 0) _ _ Γᵀ _
      (@Paper002.measurable_closed_phi Ω (fil 0) p q _ _ hstate (hrp j))
  have hBadp : MeasurableSet Badp:=auxiliary_energy_failure_measurable _
    (fun t=>(projected_auxiliary_score_measurable fil E F c Mp hMpm rrp hrrpm w hw t).mono (fil.le t) le_rfl) _
    ((initial_prior_clock_measurable (fil 0) Mp hMpm).mono (fil.le 0) le_rfl) cstar Rstar
  have hsub : Bad⊆Badp:=by
    intro ω hω
    obtain ⟨T,hT⟩:=hω.2
    have hstate : sp ω=s₀ ω:=(heq ω hω.1).1
    have hpaths : (fun j=>rp j ω)=(fun j=>ref j ω):=funext ((heq ω hω.1).2.1)
    have hMpeq : Mp ω=M₀ ω:=by simp only [Mp,M₀,hstate]
    have hrrpeq : (fun j=>rrp j ω)=(fun j=>rr j ω):=by
      funext j
      change Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>rp i ω) 0 j) (rp j ω)=_
      rw [hpaths,show rp j ω=ref j ω from congrFun hpaths j]
    refine ⟨T,?_⟩
    simpa only [projectedAuxiliaryScore,initialReferenceEnvelope,GramCov.AuxiliaryCovariance.auxiliaryScore,
      GramCov.AuxiliaryCovariance.idealRegressor,hMpeq,show ∀j,rrp j ω=rr j ω from congrFun hrrpeq] using hT
  have hind : Bad.indicator (fun _=>(1:ℝ))≤Badp.indicator (fun _=>(1:ℝ)):=by
    intro ω
    by_cases he : ω∈Bad
    · rw [Set.indicator_of_mem he,Set.indicator_of_mem (hsub he)]
    · rw [Set.indicator_of_notMem he]
      exact Set.indicator_nonneg (fun _ _=>zero_le_one) ω
  exact ⟨hBad,(condExp_mono (m:=fil 0) ((integrable_const (μ:=μ) (1:ℝ)).indicator hBad)
    ((integrable_const (μ:=μ) (1:ℝ)).indicator hBadp) (ae_of_all μ hind)).trans hp⟩

end GramCov.AuxiliaryScore
