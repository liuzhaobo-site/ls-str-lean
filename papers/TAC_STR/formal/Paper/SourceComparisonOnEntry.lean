import Paper.SourceEntryProbability

set_option autoImplicit false
set_option maxHeartbeats 15000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
  MeasureTheory ProbabilityTheory Filter Set Paper002.Moment.BurstWindow
open scoped BigOperators ENNReal ProbabilityTheory Classical

/-- Both actual stochastic comparison corrections have one entry-localized small remainder. Original entry assumptions are never required outside Entry. -/
theorem source_actual_comparison_remainders_on_entry {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀z : ℂ,‖z‖≤1→((impulseInputPolynomial p q truth).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (F : GramCov.RLS.Mat m) (c : Vec m) (hc : ∀i,Summable (fun j=>|((F^j)*ᵥc) i|))
    (Y v Cd Cstop K c0 δ : ℝ) (hY : 0≤Y) (hv : 0<v) (hCd : 0≤Cd)
    (hCstop : 0≤Cstop) (hK : 0≤K) (hc0 : 0<c0)
    (Entry : Set Ω) (hEntry : MeasurableSet[ℱ 0] Entry)
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[ℱ 0] s₀)
    (hI : ∀ω∈Entry,(s₀ ω).1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable[ℱ 0] (r j)) (hrY : ∀j ω,|r j ω|≤Y)
    (hw : ∀j,Measurable[ℱ (j+1)] (w j)) (hmean : ∀j,μ[w j|ℱ j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|ℱ j]=ᵐ[μ]fun _=>v)
    (L H D : Ω→ℝ) (hLm : Measurable[ℱ 0] L) (hHm : Measurable[ℱ 0] H) (hDm : Measurable[ℱ 0] D)
    (hL : ∀ω∈Entry,1≤L ω) (hH : ∀ω∈Entry,L ω≤H ω)
    (hD : ∀ω∈Entry,0≤D ω) (hDL : ∀ω∈Entry,D ω≤L ω) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let E:=strongEmbedding m (k+1)
    let M0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
    let run:=fun t ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) t
    let M:=fun t ω=>Γᵀ*(run t ω).1.2*Γ
    let ee:=fun t ω=>canonicalError p q m k truth (run t ω).1.1 Ac Bc S W hbij
    let e:=fun t ω=>coordinateVector (ee t ω)
    let rr:=fun t ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 t) (r t ω)
    let Rraw:=fun t ω=>Eᵀ*(GramCov.initialReferenceEnvelope (M0 ω) (E*Eᵀ) (fun j=>rr j ω) t)⁻¹
    let d:=fun t ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) t-
      Paper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 t) (r t ω)-
      Paper002.closedPhi p q (fixedStateRun p q truth truth 0 (fun i=>w i ω) t) 0)
    let CC:=fun t ω=>GramCov.referenceCross (fun j : Fin t=>linearNoiseRun F c w j.val ω) (fun j=>rr j.val ω)
    let BB:=fun t ω=>referenceEnvelope (M0 ω) (E*Eᵀ) (fun j=>rr j ω) (H ω) t
    (∀ω∈Entry,∀x,L ω*coordinateSquare x≤x ⬝ᵥ(M0 ω*ᵥx))→
    (∀t ω,ω∈Entry→‖euclideanOperator (Rraw t ω)‖≤K/(L ω+t))→
    ∃J X R : Ω→ℝ,Measurable R ∧ Integrable R μ ∧ R=ᵐ[μ](fun ω=>J ω+X ω) ∧
      (0≤ᵐ[μ]J) ∧ (0≤ᵐ[μ]X) ∧ (0≤ᵐ[μ]R) ∧
      (∀ε : ℝ,0<ε→∀η : ℝ,0<η→∃Lstar : ℝ,1≤Lstar ∧
        ∀ᵐω∂μ,ω∈Entry→Lstar≤L ω→
          μ[({ω|ω∈Entry ∧ ε*L ω<R ω}).indicator (fun _=>(1:ℝ))|ℱ 0] ω≤η) ∧
      (∀ᵐω∂μ,ω∈Entry→∀N : ℕ,
        (∀j<N,(∑i∈Finset.range (j+1),‖WithLp.toLp 2 (d i ω)‖^2)≤Cd*(D ω+Real.log (1+((j+1:ℕ):ℝ)/H ω)))→
        (∑t∈Finset.range N,‖WithLp.toLp 2 (Rraw t ω*ᵥ(∑j∈Finset.range t,w j ω • d j ω))‖^2)≤J ω) ∧
      (∀ᵐω∂μ,ω∈Entry→∀N : ℕ,
        (∀j<N,‖ee j ω‖≤δ)→(∀j<N,Paper002.closedGain p q (run j ω)≠0)→
        (∀j<N,∀x,c0*(x ⬝ᵥ(BB j ω*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))→
        (∀j<N,e j ω ⬝ᵥ(M j ω*ᵥe j ω)≤Cstop*(D ω+Real.log (1+(j:ℝ)/H ω)))→
        (∑t∈Finset.range N,(‖WithLp.toLp 2 ((Rraw t ω*E)*ᵥ(CC t ω*ᵥe t ω))‖^2+
          ‖WithLp.toLp 2 (Rraw t ω*ᵥ((CC t ω)ᵀ*ᵥ(Eᵀ*ᵥe t ω)))‖^2))≤X ω) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let E:=strongEmbedding m (k+1)
  let M0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
  let run:=fun t ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) t
  let M:=fun t ω=>Γᵀ*(run t ω).1.2*Γ
  let ee:=fun t ω=>canonicalError p q m k truth (run t ω).1.1 Ac Bc S W hbij
  let e:=fun t ω=>coordinateVector (ee t ω)
  let rr:=fun t ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 t) (r t ω)
  let Rraw:=fun t ω=>Eᵀ*(GramCov.initialReferenceEnvelope (M0 ω) (E*Eᵀ) (fun j=>rr j ω) t)⁻¹
  let Rmask:=fun t ω=>if ω∈Entry then Rraw t ω else 0
  let d:=fun t ω=>Γᵀ*ᵥ(Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) t-
    Paper002.closedPhi p q (fixedStateRun p q truth truth (fun i=>r i ω) 0 t) (r t ω)-
    Paper002.closedPhi p q (fixedStateRun p q truth truth 0 (fun i=>w i ω) t) 0)
  let Lc:=Entry.piecewise L (fun _=>1)
  let Hc:=Entry.piecewise H (fun _=>1)
  let Dc:=Entry.piecewise D (fun _=>0)
  obtain ⟨hLcm,hHcm,hDcm,hLc,hHc,hDc,hDLc,heq⟩:=source_comparison_entry_scales ℱ Entry hEntry L H D hLm hHm hDm hL hH hD hDL
  have hLeq (ω : Ω) (he : ω∈Entry) : Lc ω=L ω:=(heq ω he).1
  have hHeq (ω : Ω) (he : ω∈Entry) : Hc ω=H ω:=(heq ω he).2.1
  have hDeq (ω : Ω) (he : ω∈Entry) : Dc ω=D ω:=(heq ω he).2.2
  intro hprior hRentry
  have hRcap (t : ℕ) (ω : Ω) (he : ω∈Entry) : ‖euclideanOperator (Rraw t ω)‖≤K/(Lc ω+t):=by
    rw [hLeq ω he]
    exact hRentry t ω he
  let J:=fun ω=>∑'t,‖WithLp.toLp 2 (retainedScore Rmask d Hc Dc Cd (fun _ _=>True) w t ω)‖^2
  have hJ:=source_actual_martingale_on_entry μ ℱ Entry hEntry p q m k truth Ac Bc S W s₀ hs r w hr hw hmean
    v hv hvar Lc Hc Dc hLcm hHcm hDcm Cd K 1 hCd hK zero_le_one hLc hHc hDc (fun ω=>by simpa only [one_mul] using hDLc ω) hRcap
  obtain ⟨Q,hQ,hCross⟩:=source_actual_cross_on_entry μ p q m k truth hmin Ac Bc S W hbij F c hc Y hY
  have hpriorcap (ω : Ω) (he : ω∈Entry) (x : Vec (m+(k+1))) : Lc ω*coordinateSquare x≤x ⬝ᵥ(M0 ω*ᵥx):=by
    rw [hLeq ω he]
    exact hprior ω he x
  have hX:=hCross ℱ Entry hEntry s₀ hs hI r w hr hrY hw hmean v hv hvar Lc Hc Dc hLcm hHcm hDcm
    Cstop K c0 δ hCstop hK hc0 hLc hHc hDc hDLc hpriorcap hRcap
  let BBc:=fun t ω=>referenceEnvelope (M0 ω) (E*Eᵀ) (fun j=>rr j ω) (Hc ω) t
  let keepraw:=sourceAdmissible ee (fun t ω=>Paper002.closedGain p q (run t ω)) BBc M Dc Hc δ c0 Cstop
  let CC:=fun t ω=>GramCov.referenceCross (fun j : Fin t=>linearNoiseRun F c w j.val ω) (fun j=>rr j.val ω)
  let u:=fun t ω=>‖WithLp.toLp 2 ((Rmask t ω*E)*ᵥ(CC t ω*ᵥe t ω))‖^2+
    ‖WithLp.toLp 2 (Rmask t ω*ᵥ((CC t ω)ᵀ*ᵥ(Eᵀ*ᵥe t ω)))‖^2
  let X:=fun ω=>∑'t,({ω|ω∈Entry ∧ keepraw t ω}).indicator (u t) ω
  let κ:=v*∑i,(∑'j,|((F^j)*ᵥc) i|)^2
  let CJ:=2*v*(m:ℝ)*K^2*Cd
  let CX:=2*(Cstop/c0)*(κ*K^2*((m+(k+1):ℕ):ℝ)+κ*K^2*Q^2)
  have hCJ : 0≤CJ:=by dsimp only [CJ];positivity
  have hCX : 0≤CX:=by dsimp only [CX,κ];positivity
  obtain ⟨R,hRm,hReq,hRi,hRn,hRprob⟩:=comparison_remainder_on_entry_probability μ ℱ Entry hEntry J X L D Lc Dc
    hJ.2.1 hX.2.1 hJ.2.2.1 hX.2.2.1 hLm hLcm hLc hDLc
    (fun ω he=>⟨hLeq ω he,hDeq ω he⟩) CJ CX hCJ hCX hJ.2.2.2.1 hX.2.2.2.1
  refine ⟨J,X,R,hRm,hRi,hReq,hJ.2.2.1,hX.2.2.1,hRn,?_,?_,?_⟩
  · intro ε hε η hη
    exact (hRprob ε hε).2 η hη
  · filter_upwards [hJ.2.2.2.2] with ω hfin
    intro he N hbudget
    apply hfin he N
    intro j hj
    simpa only [hHeq ω he,hDeq ω he] using hbudget j hj
  · filter_upwards [hX.2.2.2.2] with ω hfin
    intro he N hball hgain hcompare hV
    have hkeep (j : ℕ) (hj : j<N) : ω∈Entry ∧ keepraw j ω:=by
      refine ⟨he,hball j hj,hgain j hj,?_,?_⟩
      · simpa only [BBc,hHeq ω he] using hcompare j hj
      · simpa only [hHeq ω he,hDeq ω he] using hV j hj
    have hh:=hfin N hkeep
    change (∑t∈Finset.range N,u t ω)≤X ω at hh
    dsimp only [u] at hh
    have hmask (t : ℕ) : Rmask t ω=Rraw t ω:=if_pos he
    simpa only [hmask] using hh

end GramCov.RecordMeasure
