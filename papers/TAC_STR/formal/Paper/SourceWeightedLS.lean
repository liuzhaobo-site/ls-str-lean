import Paper.SourcePriorScale
import Paper.ObservedInitialState
import Paper.LocalWeightedEnergy

set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking GramCov.GrowthState
open scoped BigOperators ProbabilityTheory ENNReal MatrixOrder
namespace GramCov.LocalEnergy

theorem source_coordinate_weighted_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q m k : ℕ) (truth : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Y v s K ηprob : ℝ) (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hη : 0<ηprob) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    ∃Kprior δ C R : ℝ,1≤Kprior ∧ 0<δ ∧ 0≤C ∧ 0≤R ∧
      ∀(F : Filtration ℕ mΩ) (s₀ : Ω→Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ),
      (∀ω,(s₀ ω).1.2.PosDef)→Measurable[F 0] s₀→
      (∀j,Measurable[F 0] (r j))→(∀j ω,|r j ω|≤Y)→
      (∀j,Measurable[F (j+1)] (w j))→(∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>v)→
      (∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
      (∀ᵐω∂μ,∀j,Paper002.closedGain p q (Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j)≠0)→
      let run:=fun j ω=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let e:=fun j ω=>canonicalError p q m k truth (run j ω).1.1 Ac Bc S W hbij
      let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
      let φ:=fun j ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let hh:=fun j ω=>Paper002.leverage (Paper002.information (A0 ω) (fun i=>φ i ω) j) (φ j ω)
      let ε:=fun j ω=>Paper002.closedResidual p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
      let V:=fun j ω=>coordinateVector (e j ω) ⬝ᵥ((Γᵀ*(run j ω).1.2*Γ)*ᵥcoordinateVector (e j ω))
      ∃G : Set Ω,MeasurableSet G ∧ ((fun _=>1-ηprob)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|F 0]) ∧
        ∀ω∈G,∀(L H : ℝ) (N : ℕ),Kprior≤L→L≤H→
          (∀x : Vec (m+(k+1)),L*coordinateSquare x≤x ⬝ᵥ(A0 ω*ᵥx))→
          (∀j<N,Paper002.closedGain p q (run j ω)≠0)→(∀j<N,‖e j ω‖≤δ)→
          V N ω+(∑j∈Finset.range N,(ε j ω)^2/(1+hh j ω))≤
            C*(1+V 0 ω+‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2+R+
              Real.log (H/L)+Real.log (1+(N:ℝ)/H)) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  obtain ⟨M,δp,Cp,Cinfo,Rls,Rw,hM,hδp,hCp,hCinfo,hRls,hRw,hprob⟩:=
    actual_local_weighted_probability μ p q truth hB Y v s K ηprob hv hs hs4 hK hη
  obtain ⟨Kprior,hKprior,hscale⟩:=source_physical_prior_scale p q m k Ac Bc S W hbij
  obtain ⟨Cinit,hCinit,hinit⟩:=observed_initial_state_energy_bound p q truth hB M hM
  let d:=((p+(q+1):ℕ):ℝ)
  let A:=1+d+d*Cinit
  let R:=Rls+d*(Real.log (1+Cinfo)+1+Rw+Real.log Kprior)
  have hd : 0≤d:=Nat.cast_nonneg _
  have hA1 : 1≤A:=by dsimp only [A];nlinarith only [hd,mul_nonneg hd hCinit]
  have hAd : d≤A:=by dsimp only [A];nlinarith only [mul_nonneg hd hCinit]
  have hAC : d*Cinit≤A:=by dsimp only [A];nlinarith only [hd]
  have hKp : 0<Kprior:=zero_lt_one.trans_le hKprior
  have hR : 0≤R:=by
    have hlogC : 0≤Real.log (1+Cinfo):=Real.log_nonneg (by linarith)
    have hlogK : 0≤Real.log Kprior:=Real.log_nonneg hKprior
    dsimp only [R]
    positivity
  let δ:=δp/(1+‖parameterErrorEmbedding p q m k Ac Bc S W‖)
  have hδ : 0<δ:=div_pos hδp (by positivity)
  refine ⟨Kprior,δ,Cp*A,R,hKprior,hδ,mul_nonneg hCp (zero_le_one.trans hA1),hR,?_⟩
  intro F s₀ r w hI hs₀ hr hrb hw hmean hvar hhigh hdefined
  let trim:=fun ω=>observedInitialState p q (s₀ ω)
  have htm : Measurable[F 0] trim:=@observed_initial_state_measurable Ω (F 0) p q s₀ hs₀
  have hti (ω : Ω) : (trim ω).1.2.PosDef:=hI ω
  have hobs (j : ℕ) (ω : Ω):=observed_initial_run_same p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  have hgainEq (j : ℕ) (ω : Ω) :
      Paper002.closedGain p q (Paper002.closedRun p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j)=
      Paper002.closedGain p q (Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j):=by
    dsimp only [Paper002.closedGain]
    rw [(hobs j ω).1]
  have hdefinedTrim : ∀ᵐω∂μ,∀j,Paper002.closedGain p q
      (Paper002.closedRun p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j)≠0:=by
    filter_upwards [hdefined] with ω hω
    intro j
    rw [hgainEq]
    exact hω j
  obtain ⟨G,hG,hp,hGbound⟩:=hprob F trim r w hti htm hr hrb hw hmean hvar hhigh hdefinedTrim
  refine ⟨G,hG,hp,?_⟩
  intro ω hω L H N hLK hLH hprior hgain hsmall
  let run:=fun j=>Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
  let trun:=fun j=>Paper002.closedRun p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j
  let e:=fun j=>canonicalError p q m k truth (run j).1.1 Ac Bc S W hbij
  let phi:=Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)
  let cphi:=fun j=>Γᵀ*ᵥphi j
  let A0:=Γᵀ*(s₀ ω).1.2*Γ
  let V:=fun j=>coordinateVector (e j) ⬝ᵥ((Γᵀ*(run j).1.2*Γ)*ᵥcoordinateVector (e j))
  let hh:=fun j=>Paper002.leverage (Paper002.information A0 cphi j) (cphi j)
  let eps:=Paper002.closedResidual p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω)
  have hL0 : 0<L:=hKp.trans_le hLK
  have hH0 : 0<H:=hL0.trans_le hLH
  obtain ⟨hLp,hLpL,hAL⟩:=hscale (s₀ ω).1.2 L (hI ω) hLK hprior
  have hsmallp (j : ℕ) (hj : j<N) : ‖WithLp.toLp 2 ((trun j).1.1-truth)‖≤δp:=by
    rw [congrArg Prod.fst (hobs j ω).1]
    exact source_canonical_ball_physical p q m k truth (run j).1.1 Ac Bc S W hbij δp (hsmall j hj)
  have hraw:=hGbound ω hω (L/Kprior) H N hLp (hLpL.trans hLH) hAL
    (fun j hj=>by rw [hgainEq];exact hgain j hj) hsmallp
  have hphiEq (j : ℕ) :
      Paper002.closedTrajectory p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j=phi j:=
    observed_initial_trajectory p q truth (s₀ ω) _ _ j
  have hepsEq (j : ℕ) : Paper002.closedResidual p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j=eps j:=by
    unfold Paper002.closedResidual
    rw [hphiEq]
    rfl
  have hlevEq (j : ℕ) : Paper002.leverage (trun j).1.2
      (Paper002.closedTrajectory p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j)=hh j:=by
    rw [hphiEq,congrArg Prod.snd (hobs j ω).1]
    have hi:=source_closed_coordinate_information p q m k truth Ac Bc S W (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j
    dsimp only at hi
    dsimp only [hh,cphi,A0]
    rw [←hi]
    exact (rectangular_leverage_identity Γ (run j).1.2
      (Paper002.closed_information_positive p q truth (s₀ ω) (hI ω) _ _ j)
      (source_coordinate_bijective p q m k Ac Bc S W hbij) (phi j)).symm
  have hVEq (j : ℕ) : Paper002.energy (trun j).1.2 ((trun j).1.1-truth)=V j:=by
    rw [(hobs j ω).1]
    exact (source_coordinate_energy_identity p q m k truth (run j).1.1 Ac Bc S W hbij (run j).1.2).symm
  change Paper002.energy (trun N).1.2 ((trun N).1.1-truth)+
    (∑j∈Finset.range N,(Paper002.closedResidual p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j)^2/
      (1+Paper002.leverage (trun j).1.2 (Paper002.closedTrajectory p q truth (trim ω) (fun i=>r i ω) (fun i=>w i ω) j)))≤
    Cp*(Paper002.energy (trun 0).1.2 ((trun 0).1.1-truth)+Rls+d*(Real.log (1+Cinfo)+1+
      trueplantStateEnergy p q truth hB M (trim ω)+Rw+Real.log (H/(L/Kprior))+Real.log (1+(N:ℝ)/H))) at hraw
  simp_rw [hVEq,hepsEq,hlevEq] at hraw
  rw [prior_scale_log_clock L H Kprior hL0 hH0 hKp] at hraw
  have hVp : 0≤V 0:=by
    rw [←hVEq]
    simpa only [Paper002.energy,star_trivial] using (hI ω).posSemidef.2 ((s₀ ω).1.1-truth)
  have hMs : 0≤‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2:=sq_nonneg _
  have hlogHL : 0≤Real.log (H/L):=Real.log_nonneg ((le_div_iff₀ hL0).mpr (by simpa using hLH))
  have hell : 0≤Real.log (1+(N:ℝ)/H):=Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hH0.le))
  have hstate:=hinit (s₀ ω)
  have hVscale:=mul_le_mul_of_nonneg_right hA1 hVp
  have hRscale:=mul_le_mul_of_nonneg_right hA1 hR
  have hMscale:=mul_le_mul_of_nonneg_right hAC hMs
  have hHLscale:=mul_le_mul_of_nonneg_right hAd hlogHL
  have hellscale:=mul_le_mul_of_nonneg_right hAd hell
  have hstateScale:=mul_le_mul_of_nonneg_left hstate hd
  have hinner : V 0+Rls+d*(Real.log (1+Cinfo)+1+trueplantStateEnergy p q truth hB M (trim ω)+Rw+
      (Real.log (H/L)+Real.log Kprior)+Real.log (1+(N:ℝ)/H))≤
      A*(1+V 0+‖WithLp.toLp 2 (physicalHistory p q (s₀ ω))‖^2+R+Real.log (H/L)+Real.log (1+(N:ℝ)/H)):=by
    dsimp only [R] at hRscale ⊢
    nlinarith only [hVscale,hRscale,hMscale,hHLscale,hellscale,hstateScale,zero_le_one.trans hA1]
  exact hraw.trans ((mul_le_mul_of_nonneg_left hinner hCp).trans_eq (by ring))

end GramCov.LocalEnergy
