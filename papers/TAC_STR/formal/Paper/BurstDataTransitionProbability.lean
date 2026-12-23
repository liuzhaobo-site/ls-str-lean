import Paper.BurstDataTransition
import Paper.SourceSelectedConditional
set_option autoImplicit false
set_option maxHeartbeats 6500000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Asymptotics Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal MatrixOrder Topology
namespace GramCov.FrozenTracking
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.GrowthState
  GramCov.CanonicalNoise GramCov.GlobalActual Paper002.Moment.BurstWindow
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
-- latex/main.tex:1034-1055. The original finite terminal Entry slice has conditional probability at least 3/4 on the actual known burst data.
theorem source_burst_data_transition_probability (p q a k : ℕ)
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
      s_init.1.2.PosDef → (∀t,Measurable[F 0] (r t)) → (∀t ω,|r t ω|≤Y) →
      (∀t,Measurable[F (t+1)] (w t)) →
      (∀t,n+(p+(q+1))≤t → μ[w t|F t]=ᵐ[μ]fun _=>0) →
      (∀t,n+(p+(q+1))≤t → μ[(fun ω=>w t ω^2)|F t]=ᵐ[μ]fun _=>v) →
      (∀t,n+(p+(q+1))≤t → positiveConditionalMoment (F t) μ (fun ω=>ENNReal.ofReal (|w t ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K) →
      ∀(ξ : ℕ→Ω→Vec (a+1)) (Cξ : Ω→ℝ),(∀ω,0≤Cξ ω) →
      (∀t ω,‖WithLp.toLp 2 (ξ t ω)‖≤Cξ ω*τ^t) →
      (∀t,Measurable[F t] (ξ t)) → Measurable[F 0] Cξ →
      ∀Zprior : Matrix (Fin (a+1)) (Fin (k+1)) ℝ,
      let κ:=Real.log (Real.exp 1+(n:ℝ))
      let uactual:=fun ω=>(Paper002.closedInput p q
        (Paper002.closedRun p q truth s_init (fun t=>r t ω) (fun t=>w t ω) n) (r n ω))^2
      let Uamp:=fun ω=>max ((n:ℝ)^γ₁) (uactual ω)
      let J:=fun ω=>Uamp ω/κ^((p+(q+1))-1)
      let T:=fun ω=>Nat.ceil (J ω*κ^(2*((p+(q+1))-1)))
      (∀j : ℕ,MeasurableSet[F (n+(p+(q+1))+j)] {ω | sourceTerminalData p q (a+1) k truth Γ Ac Bc Pfull cP Fmat cn
        (Γ*(1-P)) s_init r w ξ Zprior (fun x=>c*J x/2) Lstar ζentry n j ω}) ∧
      Measurable[F (n+(p+(q+1)))] T ∧
      ∀ᵐω∂μ,(n:ℝ)^γ₁≤uactual ω →
        sourceBurstData p q (a+1) k truth P Γ Ac Bc Pfull cP Fmat cn s_init r w ξ Cξ τ γ Zprior aprior A ε0 n ω →
        (3/4:ℝ)≤μ[({x | sourceTerminalData p q (a+1) k truth Γ Ac Bc Pfull cP Fmat cn (Γ*(1-P))
          s_init r w ξ Zprior (fun x=>c*J x/2) Lstar ζentry n (T x) x}).indicator (fun _=>(1:ℝ))|F (n+(p+(q+1)))] ω := by
  dsimp only
  let Fmat:=conjugateState U (companionMatrix b)
  let cn:=U*ᵥinputImpulse b
  let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P : Mat ((a+1)+(k+1)):=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  obtain ⟨c,ε0,hc,hε0,hmain⟩:=source_burst_data_transition_event (μ:=μ) p q a k e truth hB Ac Bc S W hbij hAc Dpoly
    hmodelA hmodelB hDpoly hdk hAdeg hBdeg hmin Pfull cP hcP b hpoly U hU τ hτ hτ1 γclock hg0 hg1
    aprior A Y v s K ha hA hv hs hs4 hK hY hγs γ γ₁ hγ hγγ₁ hγ₁ hγ₁1
  refine ⟨c,ε0,hc,hε0,?_⟩
  intro Lstar ζentry hζentry
  filter_upwards [hmain Lstar ζentry hζentry] with n hn
  intro F s_init r w hI hr hrb hw hmean hvar hhigh ξ Cξ hCξ hξ hξm hCξm Zprior
  let N:=n+(p+(q+1))
  let κ:=Real.log (Real.exp 1+(n:ℝ))
  let uactual:=fun ω=>(Paper002.closedInput p q
    (Paper002.closedRun p q truth s_init (fun t=>r t ω) (fun t=>w t ω) n) (r n ω))^2
  let Uamp:=fun ω=>max ((n:ℝ)^γ₁) (uactual ω)
  let J:=fun ω=>Uamp ω/κ^((p+(q+1))-1)
  let T:=fun ω=>Nat.ceil (J ω*κ^(2*((p+(q+1))-1)))
  let L:=fun ω=>c*J ω/2
  let Slice:=fun j : ℕ=>{ω | sourceTerminalData p q (a+1) k truth Γ Ac Bc Pfull cP Fmat cn (Γ*(1-P))
    s_init r w ξ Zprior L Lstar ζentry n j ω}
  have hu : Measurable[F N] uactual:=by
    have hrun:=source_closed_run_adapted F p q truth (fun _=>s_init) measurable_const r w hr hw n
    exact ((@Paper002.measurable_closed_input Ω (F n) p q _ _ hrun
      ((hr n).mono (F.mono (Nat.zero_le n)) le_rfl)).pow_const 2).mono (F.mono (by dsimp [N];omega)) le_rfl
  have hJm : Measurable[F N] J:=(measurable_const.max hu).div_const _
  have hTm : Measurable[F N] T:=by
    letI : MeasurableSpace Ω:=F N
    exact (hJm.mul_const _).nat_ceil
  have hLm : Measurable[F N] L:=(hJm.const_mul c).div_const 2
  have hSlices (j : ℕ) : MeasurableSet[F (N+j)] (Slice j):=
    source_terminal_data_adapted F p q (a+1) k truth Γ Ac Bc hAc Pfull cP Fmat cn (Γ*(1-P)) s_init r w hr hw
      ξ hξm Zprior L Lstar ζentry n j hLm
  have hSelected:=conditional_selected_event_identity (F N) μ (F.le N) Slice
    (fun j=>(F.le (N+j)) _ (hSlices j)) T hTm
  let Good : Set Ω:={ω | (n:ℝ)^γ₁≤uactual ω}∩{ω | sourceBurstData p q (a+1) k truth P Γ Ac Bc Pfull cP Fmat cn
    s_init r w ξ Cξ τ γ Zprior aprior A ε0 n ω}
  have hGood : MeasurableSet[F N] Good:=by
    have hLarge : MeasurableSet[F N] {ω | (n:ℝ)^γ₁≤uactual ω}:=by
      letI : MeasurableSpace Ω:=F N
      exact measurableSet_le measurable_const hu
    exact hLarge.inter (source_burst_data_adapted F p q (a+1) k truth P Γ Ac Bc hAc Pfull cP Fmat cn s_init r w
      hr hw ξ hξm Cξ hCξm τ γ Zprior aprior A ε0 n)
  obtain ⟨E,hE,hEP,hEB⟩:=hn F s_init r w hI hr hrb hw hmean hvar hhigh ξ Cξ hCξ hξ Zprior
  have hsub : E∩Good⊆{x | x∈Slice (T x)}:=by
    rintro ω ⟨hω,hg⟩
    exact hEB ω hω hg.1 hg.2
  have hp:=source_terminal_probability_on_known_data μ (F N) (F.le N) Good E {x | x∈Slice (T x)} hGood hE hSelected.1
    (3/4) hEP hsub
  refine ⟨hSlices,hTm,?_⟩
  filter_upwards [hp] with ω hp hlarge hdata
  exact hp ⟨hlarge,hdata⟩
end GramCov.FrozenTracking
