import Paper.BurstDataWholeSuccess
import Paper.SourceSelectedConditional
set_option autoImplicit false
set_option maxHeartbeats 6500000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Asymptotics Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal MatrixOrder Topology
namespace GramCov.FrozenTracking
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.GrowthState
  GramCov.CanonicalNoise GramCov.GlobalActual Paper002.Moment.BurstWindow
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
-- Original354 probability can retain its9/32 lower bound by spending the fixed localization loss in the actual transition budget.
theorem source_burst_data_whole_success_conditional (p q a k : ℕ)
    (e : Fin ((a+1)+(k+1)) ≃ Fin (p+(q+1))) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X])
    (S : (Fin (a+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat (a+1))
    (hbij : Function.Bijective (actualParameterMap p (q+1) (a+1) k Ac Bc S W))
    (hAc : Ac.coeff 0=0) (Dpoly : ℝ[X]) (hmodelA : 1-impulseOutputPolynomial p q truth=1+Dpoly*Ac)
    (hmodelB : impulseInputPolynomial p q truth=Dpoly*Bc)
    (hDpoly : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z Dpoly≠0) (hdk : Dpoly.natDegree≤k)
    (hAdeg : Ac.natDegree≤p) (hBdeg : Bc.natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z Bc≠0)
    (Pfull : Fin (a+1) → ℝ[X]) (cP : Fin (a+1) → ℕ → ℝ)
    (hcP : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(Pfull i:PowerSeries ℝ))
    (b : Vec (a+1)) (hpoly : Polynomial.ofFn (a+1) b=Bc)
    (U : GramCov.RLS.Mat (a+1)) (hU : IsUnit U)
    (τ : ℝ) (hτ : 0≤τ) (hτ1 : τ<1)
    (γclock : ℝ) (hg0 : 0≤γclock) (hg1 : γclock<1)
    (Mlyap δlyap Clyap κlyap : ℝ) (hMlyap : 1≤Mlyap) (hδlyap : 0<δlyap)
    (hClyap : 0<Clyap) (hκlyap : 0<κlyap) (hκlyap1 : κlyap<1)
    (hcommon : ∀(state : Paper002.ClosedState p q)(rr ww : ℝ),Paper002.closedGain p q state≠0 →
      ‖WithLp.toLp 2 (state.1.1-truth)‖≤δlyap →
      trueplantStateEnergy p q truth hB Mlyap (Paper002.closedStep p q truth state rr ww)≤
        κlyap*trueplantStateEnergy p q truth hB Mlyap state+Clyap*(rr^2+ww^2))
    (aprior A Y v s K : ℝ) (ha : 0<aprior) (hA : 0<A)
    (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hY : 0≤Y) (hγs : 1<γclock*s/2)     (γ γ₁ : ℝ) (hγ : 0≤γ) (hγγ₁ : γ<γ₁)
    (hγ₁ : 0<γ₁) (hγ₁1 : γ₁<1) :
    let Fmat:=conjugateState U (companionMatrix b)
    let cn:=U*ᵥinputImpulse b
    let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat ((a+1)+(k+1)):=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∃c ε0 : ℝ,0<c ∧ 0<ε0 ∧
      ∀Lstar ζentry : ℝ,0<ζentry → ∀ᶠ(n : ℕ) in (atTop : Filter ℕ),
      ∀(F : Filtration ℕ mΩ) (s_init : Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ),
      ∀(hI : s_init.1.2.PosDef), (∀t,Measurable[F 0] (r t)) → (∀t ω,|r t ω|≤Y) →
      (∀t,Measurable[F (t+1)] (w t)) →
      (∀t,n+(p+(q+1))≤t → μ[w t|F t]=ᵐ[μ]fun _=>0) →
      (∀t,n+(p+(q+1))≤t → μ[(fun ω=>w t ω^2)|F t]=ᵐ[μ]fun _=>v) →
      (∀t,n+(p+(q+1))≤t → positiveConditionalMoment (F t) μ (fun ω=>ENNReal.ofReal (|w t ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K) →
      ∀(χ : ℕ→Vec (a+1)) (Cξ : ℝ),0≤Cξ →
      (∀t,‖WithLp.toLp 2 (χ t)‖≤Cξ*τ^t) →
      ∀Zprior : Matrix (Fin (a+1)) (Fin (k+1)) ℝ,
      let κ:=Real.log (Real.exp 1+(n:ℝ))
      let uactual:=fun ω=>(Paper002.closedInput p q
        (Paper002.closedRun p q truth s_init (fun t=>r t ω) (fun t=>w t ω) n) (r n ω))^2
      let Uamp:=uactual
      let J:=fun ω=>Uamp ω/κ^((p+(q+1))-1)
      let T:=fun ω=>Nat.ceil (J ω*κ^(2*((p+(q+1))-1)))
      (∀j : ℕ,MeasurableSet[F (n+(p+(q+1))+j)] {ω | sourceWholeTransitionSlice p q (a+1) k truth Ac Bc S W hbij Pfull cP Fmat cn (Γ*(1-P))
        s_init hI r w χ Zprior δlyap Lstar ζentry n j ω}) ∧
      Measurable[F (n+(p+(q+1)))] T ∧
      ∀ᵐω∂μ,(n:ℝ)^γ₁≤uactual ω →
        sourceBurstData p q (a+1) k truth P Γ Ac Bc Pfull cP Fmat cn s_init r w (fun t _=>χ t) (fun _=>Cξ) τ γ Zprior aprior A ε0 n ω →
        (7/8:ℝ)≤μ[({x | sourceWholeTransitionSuccess p q (a+1) k truth Ac Bc S W hbij Pfull cP Fmat cn (Γ*(1-P))
          s_init hI r w χ Zprior δlyap Lstar ζentry γ₁ n x}).indicator (fun _=>(1:ℝ))|F (n+(p+(q+1)))] ω := by
  dsimp only
  let Fmat:=conjugateState U (companionMatrix b)
  let cn:=U*ᵥinputImpulse b
  let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P : Mat ((a+1)+(k+1)):=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  obtain ⟨c,ε0,hc,hε0,hmain⟩:=source_burst_data_whole_success_event (μ:=μ) p q a k e truth hB Ac Bc S W hbij hAc Dpoly
    hmodelA hmodelB hDpoly hdk hAdeg hBdeg hmin Pfull cP hcP b hpoly U hU τ hτ hτ1 γclock hg0 hg1
    Mlyap δlyap Clyap κlyap hMlyap hδlyap hClyap hκlyap hκlyap1 hcommon
    aprior A Y v s K ha hA hv hs hs4 hK hY hγs γ γ₁ hγ hγγ₁ hγ₁ hγ₁1
  refine ⟨c,ε0,hc,hε0,?_⟩
  intro Lstar ζentry hζentry
  filter_upwards [hmain Lstar ζentry hζentry] with n hn
  intro F s_init r w hI hr hrb hw hmean hvar hhigh χ Cξ hCξ hχ Zprior
  let N:=n+(p+(q+1))
  let κ:=Real.log (Real.exp 1+(n:ℝ))
  let uactual:=fun ω=>(Paper002.closedInput p q
    (Paper002.closedRun p q truth s_init (fun t=>r t ω) (fun t=>w t ω) n) (r n ω))^2
  let T:=fun ω=>Nat.ceil ((uactual ω/κ^((p+(q+1))-1))*κ^(2*((p+(q+1))-1)))
  let Target : Set Ω:={ω | sourceWholeTransitionSuccess p q (a+1) k truth Ac Bc S W hbij Pfull cP Fmat cn (Γ*(1-P))
    s_init hI r w χ Zprior δlyap Lstar ζentry γ₁ n ω}
  have hu : Measurable[F N] uactual:=by
    have hrun:=source_closed_run_adapted F p q truth (fun _=>s_init) measurable_const r w hr hw n
    exact ((@Paper002.measurable_closed_input Ω (F n) p q _ _ hrun
      ((hr n).mono (F.mono (Nat.zero_le n)) le_rfl)).pow_const 2).mono (F.mono (by dsimp [N];omega)) le_rfl
  have hTm : Measurable[F N] T:=by
    letI : MeasurableSpace Ω:=F N
    exact ((hu.div_const _).mul_const _).nat_ceil
  have hSlices (j : ℕ) : MeasurableSet[F (N+j)] {ω | sourceWholeTransitionSlice p q (a+1) k truth Ac Bc S W hbij Pfull cP Fmat cn (Γ*(1-P))
      s_init hI r w χ Zprior δlyap Lstar ζentry n j ω}:=
    source_whole_transition_slice_adapted F p q (a+1) k truth Ac Bc hAc S W hbij Pfull cP Fmat cn (Γ*(1-P))
      s_init hI r w hr hw χ Zprior δlyap Lstar ζentry n j
  have hTarget : MeasurableSet Target:=source_whole_transition_success_measurable F p q (a+1) k truth Ac Bc hAc S W hbij
    Pfull cP Fmat cn (Γ*(1-P)) s_init hI r w hr hw χ Zprior δlyap Lstar ζentry γ₁ n
  let Good : Set Ω:={ω | (n:ℝ)^γ₁≤uactual ω}∩{ω | sourceBurstData p q (a+1) k truth P Γ Ac Bc Pfull cP Fmat cn
    s_init r w (fun t _=>χ t) (fun _=>Cξ) τ γ Zprior aprior A ε0 n ω}
  have hGood : MeasurableSet[F N] Good:=by
    have hLarge : MeasurableSet[F N] {ω | (n:ℝ)^γ₁≤uactual ω}:=by
      letI : MeasurableSpace Ω:=F N
      exact measurableSet_le measurable_const hu
    exact hLarge.inter (source_burst_data_adapted F p q (a+1) k truth P Γ Ac Bc hAc Pfull cP Fmat cn s_init r w
      hr hw (fun t _=>χ t) (fun _=>measurable_const) (fun _=>Cξ) measurable_const τ γ Zprior aprior A ε0 n)
  obtain ⟨E,hE,hEP,hEB⟩:=hn F s_init r w hI hr hrb hw hmean hvar hhigh χ Cξ hCξ hχ Zprior
  have hsub : E∩Good⊆Target:=by
    rintro ω ⟨hω,hg⟩
    exact hEB ω hω hg.1 hg.2
  have hp:=source_terminal_probability_on_known_data μ (F N) (F.le N) Good E Target hGood hE hTarget
    (7/8) hEP hsub
  refine ⟨hSlices,hTm,?_⟩
  filter_upwards [hp] with ω hp hlarge hdata
  exact hp ⟨hlarge,hdata⟩
end GramCov.FrozenTracking
