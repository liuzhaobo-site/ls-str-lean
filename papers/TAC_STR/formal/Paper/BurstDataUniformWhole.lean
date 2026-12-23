import Paper.BurstUniformTransitionWhole
import Paper.BurstTerminalData
import Paper.OuterSource
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Asymptotics Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal MatrixOrder Topology
namespace GramCov.FrozenTracking
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.GrowthState
  GramCov.CanonicalNoise GramCov.GlobalActual Paper002.Moment.BurstWindow
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
-- latex/main.tex:995-1055. The actual burst-data tests supply the finite terminal Entry event; the clock is globally clamped and agrees with the original clock on eligible paths.
theorem source_burst_data_uniform_whole_event (p q a k : ℕ)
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
      ∀(ξ : ℕ→Ω→Vec (a+1)) (Cξ : Ω→ℝ),(∀ω,0≤Cξ ω) →
      (∀t ω,‖WithLp.toLp 2 (ξ t ω)‖≤Cξ ω*τ^t) →
      ∀Zprior : Matrix (Fin (a+1)) (Fin (k+1)) ℝ,
      let κ:=Real.log (Real.exp 1+(n:ℝ))
      let uactual:=fun ω=>(Paper002.closedInput p q
        (Paper002.closedRun p q truth s_init (fun t=>r t ω) (fun t=>w t ω) n) (r n ω))^2
      let Uamp:=fun ω=>max ((n:ℝ)^γ₁) (uactual ω)
      let J:=fun ω=>Uamp ω/κ^((p+(q+1))-1)
      let T:=fun ω=>Nat.ceil (J ω*κ^(2*((p+(q+1))-1)))
      ∃E : Set Ω,MeasurableSet E ∧ ((fun _=>(7/8:ℝ))≤ᵐ[μ]μ[E.indicator (fun _=>(1:ℝ))|F (n+(p+(q+1)))]) ∧
      ∀ω∈E,(n:ℝ)^γ₁≤uactual ω →
        sourceBurstData p q (a+1) k truth P Γ Ac Bc Pfull cP Fmat cn s_init r w ξ Cξ τ γ Zprior aprior A ε0 n ω →
        let N:=n+(p+(q+1))
        let run:=fun t=>Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) (N+t)
        let M:=fun t=>Γᵀ*(run t).1.2*Γ
        let ec:=fun t=>coordinateVector (canonicalError p q (a+1) k truth (run t).1.1 Ac Bc S W hbij)
        let afull:=fun t=>actualFullExpandedState p q (a+1) k ((a+1)+(k+1)) truth Ac Bc Pfull cP Fmat cn (Γ*(1-P))
          s_init (fun j=>r j ω) (fun j=>w j ω) t
        let qglobal:=polynomialFilter Bc (actualInputSignal p q truth s_init (fun j=>r j ω) (fun j=>w j ω))-
          polynomialFilter Ac (actualOutputSignal p q truth s_init (fun j=>r j ω) (fun j=>w j ω))
        let z:=fun t=>GramCov.linearNoiseRun Fmat cn (fun j (_ : Unit)=>w j ω) t ()
        let Z:=fun t=>Zprior+crossPrefix (fun j=>z j+ξ j ω)
          (fun j=>fun i : Fin (k+1)=>qglobal ((j:ℤ)-(i:ℤ))) t
        (∀t≤T ω,‖WithLp.toLp 2 (ec t)‖<δlyap/(‖GramCov.euclideanOperator Γ‖+1) ∧ Paper002.closedGain p q (run t)≠0 ∧
          ‖WithLp.toLp 2 ((run t).1.1-truth)‖≤δlyap) ∧
        let hMt:=(source_closed_coordinate_positive p q (a+1) k truth Ac Bc S W hbij s_init hI
          (fun j=>r j ω) (fun j=>w j ω) (N+T ω)).isHermitian
        let ell:=smallestEigenvalue (show 0<(a+1)+(k+1) by omega) (M (T ω)) hMt
        Lstar≤ell ∧
          (ec (T ω) ⬝ᵥ(M (T ω)*ᵥec (T ω))+‖WithLp.toLp 2 (afull (N+T ω))‖^2+
            1+Real.log (1+(1+‖GramCov.euclideanOperator (M (T ω))‖)/ell))/ell≤ζentry ∧
          ‖GramCov.euclideanOperator (Z (N+T ω))‖≤ell := by
  dsimp only
  let Fmat:=conjugateState U (companionMatrix b)
  let cn:=U*ᵥinputImpulse b
  let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P : Mat ((a+1)+(k+1)):=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  have hker:=actual_projected_kernel_columns p q ((a+1)+(k+1)) e truth Γ
  obtain ⟨cD,δ,δphysical,Cstate,ρstate,c,C,B,D,R,Cφ,Kcross,ζ0,δcan,
      hcD,hinv,hδ,hδp,hCs,hρs,hρs1,hc,hC,hBpos,hD,hR,hCφ,hKcross,hζ0,hδcanEq,hδcan,hmain⟩:=
    source_uniform_transition_whole_event (μ:=μ) p q a k e truth hB Ac Bc S W hbij hAc Dpoly hmodelA hmodelB hDpoly hdk
      hAdeg hBdeg hmin Pfull cP hcP b hpoly U hU ((a+1)+(k+1)) (Γ*(1-P)) hker τ hτ hτ1 γclock hg0 hg1
      Mlyap δlyap Clyap κlyap hMlyap hδlyap hClyap hκlyap hκlyap1 hcommon
      aprior A Y v s K ha hA.le hv hs hs4 hK hY hγs ((p+(q+1))-1) γ γ₁ hγ hγγ₁ hγ₁ hγ₁1
  refine ⟨c,min A ζ0,hc,lt_min hA hζ0,?_⟩
  intro Lstar ζentry hζentry
  filter_upwards [hmain Lstar ζentry hζentry] with n hn
  intro F s_init r w hI hr hrb hw hmean hvar hhigh ξ Cξ hCξ hξ Zprior
  let κ:=Real.log (Real.exp 1+(n:ℝ))
  let uactual:=fun ω=>(Paper002.closedInput p q
    (Paper002.closedRun p q truth s_init (fun t=>r t ω) (fun t=>w t ω) n) (r n ω))^2
  let Uamp:=fun ω=>max ((n:ℝ)^γ₁) (uactual ω)
  let J:=fun ω=>Uamp ω/κ^((p+(q+1))-1)
  let T:=fun ω=>Nat.ceil (J ω*κ^(2*((p+(q+1))-1)))
  have hUm : Measurable[F (n+(p+(q+1)))] Uamp:=by
    have hrun:=source_closed_run_adapted F p q truth (fun _=>s_init) measurable_const r w hr hw n
    have hu:=(@Paper002.measurable_closed_input Ω (F n) p q _ _ hrun
      ((hr n).mono (F.mono (Nat.zero_le _)) le_rfl)).pow_const 2
    exact (measurable_const.max hu).mono (F.mono (by omega)) le_rfl
  obtain ⟨E,hE,hEP,hEB⟩:=hn F (fun _=>s_init) r w (fun _=>hI) measurable_const hr hw (n+(p+(q+1))) hmean hvar hhigh
    Uamp hUm (fun ω=>le_max_left _ _) ξ Cξ hCξ hξ
  refine ⟨E,hE,hEP,?_⟩
  intro ω hω hlarge hdata
  have hUeq : Uamp ω=uactual ω:=max_eq_right hlarge
  have hκ : 1≤κ:=by
    dsimp [κ]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) n))
  have htests:=hdata
  dsimp only [sourceBurstData] at htests
  have hεA : min A ζ0≤A:=min_le_left _ _
  have hεζ : min A ζ0≤ζ0:=min_le_right _ _
  have hχ := htests.2.2.2.2.1
  have hZ := htests.2.2.2.2.2.2
  have hχ' : ‖WithLp.toLp 2 (actualFullKernelState p q ((a+1)+(k+1)) truth (Γ*(1-P)) s_init
      (fun t=>r t ω) (fun t=>w t ω) (n+(p+(q+1))))‖^2≤A*min (n:ℝ) (J ω):=by
    rw [show J ω=uactual ω/κ^((p+(q+1))-1) by dsimp [J];rw [hUeq]]
    exact hχ.trans (mul_le_mul_of_nonneg_right hεA (le_min (Nat.cast_nonneg n) (div_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans hκ) _))))
  have hV:=source_coordinate_energy_identity p q (a+1) k truth
    (Paper002.closedRun p q truth s_init (fun t=>r t ω) (fun t=>w t ω) (n+(p+(q+1)))).1.1 Ac Bc S W hbij
    (Paper002.closedRun p q truth s_init (fun t=>r t ω) (fun t=>w t ω) (n+(p+(q+1)))).1.2
  have hJactual : J ω=uactual ω/κ^((p+(q+1))-1):=by dsimp [J];rw [hUeq]
  have htdata:=hEB ω hω hχ' (fun j _=>hrb _ ω)
    (by simpa only [J,Uamp,hUeq,uactual,κ] using htests.1)
    (by dsimp only;simp only [Nat.add_zero];rw [hV];exact htests.2.1)
    (by simpa only [J,Uamp,hUeq,uactual,κ] using htests.2.2.2.1)
    (by simpa only [J,Uamp,hUeq,uactual,κ] using htests.2.2.1)
    htests.2.2.2.2.2.1 Zprior
    (by
      have hz:=hZ.trans (mul_le_mul_of_nonneg_right hεζ (sq_nonneg _))
      simpa only [J,Uamp,hUeq,uactual,κ] using hz)
  refine ⟨?_,htdata.2.2⟩
  intro t ht
  have hh:=htdata.1 t ht
  refine ⟨?_,hh.2⟩
  have hb:=hh.1.trans_le (min_le_right δ δcan)
  simpa only [hδcanEq] using hb
end GramCov.FrozenTracking
