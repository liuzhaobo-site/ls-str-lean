import Paper.BurstEigenvalueEntry
import Paper.CommonStability
import Paper.SourceCanonicalBall
import Paper.BurstGlobalTransitionJoint
import Paper.BurstTerminalEntryNormalization
import Paper.BurstTerminalMatrixOrder
import Paper.BurstTransitionClockScale
import Paper.BurstFullWeakHistory
import Paper.BurstCrossScales
import Mathlib.MeasureTheory.Function.Floor
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Asymptotics Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal MatrixOrder Topology
namespace GramCov.FrozenTracking
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.GrowthState
  GramCov.CanonicalNoise Paper002.Moment.BurstWindow
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
-- latex/main.tex:995-1055. The original full a_N, same Z_N, true ceil endpoint and all Entry conditions share one conditional event.
theorem source_original_transition_whole_event (p q a k : ℕ)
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
    (kernelDim : ℕ) (Vk : Matrix (Fin (p+(q+1))) (Fin kernelDim) ℝ)
    (hker : ∀i : Fin kernelDim,∀j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(fun d=>Vk d i)=0)
    (τ : ℝ) (hτ : 0≤τ) (hτ1 : τ<1)
    (γclock : ℝ) (hg0 : 0≤γclock) (hg1 : γclock<1)
    (aprior A Y v s K : ℝ) (ha : 0<aprior) (hA : 0≤A)
    (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hY : 0≤Y) (hγs : 1<γclock*s/2)     (scaleOrder : ℕ) (γ γ₁ : ℝ) (hγ : 0≤γ) (hγγ₁ : γ<γ₁)
    (hγ₁ : 0<γ₁) (hγ₁1 : γ₁<1) :
    let Fmat:=conjugateState U (companionMatrix b)
    let cn:=U*ᵥinputImpulse b
    let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat ((a+1)+(k+1)):=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∃ (cD : ℕ → ℝ) (δ δphysical Cstate ρstate c C B D R Cφ Kcross ζ0 Mlyap δlyap Clyap κlyap δcan : ℝ),
      Summable (fun j=>|cD j|) ∧ (Dpoly:PowerSeries ℝ)*PowerSeries.mk cD=1 ∧
      0<δ ∧ 0<δphysical ∧ 0<Cstate ∧ 0<ρstate ∧ ρstate<1 ∧ 0<c ∧ 0<C ∧ 0<B ∧ 0<D ∧ 1≤R ∧ 0<Cφ ∧ 0<Kcross ∧ 0<ζ0 ∧ 1≤Mlyap ∧ 0<δlyap ∧ 0<Clyap ∧ 0<κlyap ∧ κlyap<1 ∧ 0<δcan ∧
      (∀(state : Paper002.ClosedState p q)(rr ww : ℝ),Paper002.closedGain p q state≠0 →
        ‖WithLp.toLp 2 (state.1.1-truth)‖≤δlyap →
        trueplantStateEnergy p q truth hB Mlyap (Paper002.closedStep p q truth state rr ww)≤
          κlyap*trueplantStateEnergy p q truth hB Mlyap state+Clyap*(rr^2+ww^2)) ∧
      ∀Lstar ζentry : ℝ,0<ζentry → ∀ᶠ (n : ℕ) in (atTop : Filter ℕ),
      ∀(F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (r w : ℕ → Ω → ℝ),
      ∀(hI : ∀ω,(s₀ ω).1.2.PosDef), Measurable[F 0] s₀ →
      (∀j,Measurable[F 0] (r j)) → (∀j,Measurable[F (j+1)] (w j)) → ∀N : ℕ,
      (∀j,N≤j → μ[w j|F j]=ᵐ[μ]fun _=>0) →
      (∀j,N≤j → μ[(fun ω=>w j ω^2)|F j]=ᵐ[μ]fun _=>v) →
      (∀j,N≤j → positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K) →
      ∀(Uamp : Ω → ℝ),Measurable[F N] Uamp → (∀ω,(n:ℝ)^γ₁≤Uamp ω) →
      let κ:=Real.log (Real.exp 1+(n:ℝ))
      let Λ:=κ^(2*scaleOrder)
      let J:=fun ω=>Uamp ω/κ^scaleOrder
      let T:=fun ω=>Nat.ceil (J ω*Λ)
      ∀(ξ : ℕ → Ω → Vec (a+1)) (Cξ : Ω → ℝ),(∀ω,0≤Cξ ω) →
      (∀j ω,‖WithLp.toLp 2 (ξ j ω)‖≤Cξ ω*τ^j) →
      ∃E : Set Ω,MeasurableSet E ∧ ((fun _=>(3/4:ℝ))≤ᵐ[μ]μ[E.indicator (fun _=>(1:ℝ))|F N]) ∧
      ∀ω∈E,
      let L:=min (n:ℝ) (J ω)
      let run:=fun j=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (N+j)
      let M:=fun j=>Γᵀ*(run j).1.2*Γ
      let ec:=fun j=>coordinateVector (canonicalError p q (a+1) k truth (run j).1.1 Ac Bc S W hbij)
      let afull:=fun j=>actualFullExpandedState p q (a+1) k kernelDim truth Ac Bc Pfull cP Fmat cn Vk
        (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) j
      let qglobal:=polynomialFilter Bc (actualInputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))-
        polynomialFilter Ac (actualOutputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))
      let z:=fun j=>GramCov.linearNoiseRun Fmat cn (fun j (_ : Unit)=>w j ω) j ()
      ‖WithLp.toLp 2 (actualFullKernelState p q ((a+1)+(k+1)) truth (Γ*(1-P))
        (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N)‖^2≤A*L →
      (∀j<T ω,|r (N+j) ω|≤Y) →
      (∀x : Vec ((a+1)+(k+1)),aprior*(L*‖WithLp.toLp 2 x‖^2+
        J ω*‖WithLp.toLp 2 (P*ᵥx)‖^2)≤x ⬝ᵥ(M 0*ᵥx)) →
      ec 0 ⬝ᵥ(M 0*ᵥec 0)≤A*κ → ‖WithLp.toLp 2 (afull N)‖^2≤A*J ω*Λ →
      Matrix.trace (M 0)≤A*((n:ℝ)+J ω*Λ) →
      ‖WithLp.toLp 2 (z N)‖^2+(Cξ ω)^2*τ^(2*N)≤A*(n:ℝ)^γ →
      ∀Zprior : Matrix (Fin (a+1)) (Fin (k+1)) ℝ,
      let Z:=fun j=>Zprior+crossPrefix (fun t=>z t+ξ t ω)
        (fun t=>fun i : Fin (k+1)=>qglobal ((t:ℤ)-(i:ℤ))) j
      ‖GramCov.euclideanOperator (Z N)‖^2≤ζ0*(J ω)^2 →
      (∀t≤T ω,‖WithLp.toLp 2 (ec t)‖<min δ δcan ∧ Paper002.closedGain p q (run t)≠0 ∧
        ‖WithLp.toLp 2 ((run t).1.1-truth)‖≤δlyap) ∧
      (∀x : Vec ((a+1)+(k+1)),(c*J ω/2)*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M (T ω)*ᵥx)) ∧
      let hMt:=(source_closed_coordinate_positive p q (a+1) k truth Ac Bc S W hbij
        (s₀ ω) (hI ω) (fun j=>r j ω) (fun j=>w j ω) (N+T ω)).isHermitian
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
  obtain ⟨Mlyap,δlyap,Clyap,κlyap,hMlyap,hδlyap,hClyap,hκlyap,hκlyap1,hcommon⟩:=
    actual_common_stable_energy p q truth hB
  let δcan:=δlyap/(‖GramCov.euclideanOperator Γ‖+1)
  have hδcan : 0<δcan:=by dsimp [δcan];positivity
  obtain ⟨cD,δ,δphysical,Cstate,ρstate,c,C,B,D,R,Cφ,Kcross,hcD,hinv,hKcross,hδp,hCs,hρs,hρs1,hδ,hc,hC,hBpos,hD,hR,hCφ,hjoint⟩:=
    source_global_transition_joint_event (μ:=μ) p q a k e truth hB Ac Bc S W hbij hAc Dpoly hmodelA hmodelB hDpoly hdk
      hAdeg hBdeg hmin Pfull cP hcP b hpoly U hU kernelDim Vk hker τ hτ hτ1 γclock hg0 hg1
      aprior A Y v s K (1/16) ha hA hv hs hs4 hK (by norm_num) hY hγs
  have hsmallcross:=uniform_terminal_cross_scale_small scaleOrder γ γ₁ (((a+1)*(k+1):ℕ):ℝ) (2*Kcross) (2*B) R
    hγγ₁ hγ₁ hγ₁1 (Nat.cast_nonneg _) (by positivity) (by positivity) (zero_le_one.trans hR) (c^2/4) (by positivity)
  obtain ⟨ζ0,hζ0,hcrossscale⟩:=hsmallcross
  refine ⟨cD,δ,δphysical,Cstate,ρstate,c,C,B,D,R,Cφ,Kcross,ζ0,Mlyap,δlyap,Clyap,κlyap,δcan,hcD,hinv,hδ,hδp,hCs,hρs,hρs1,hc,hC,hBpos,hD,hR,hCφ,hKcross,hζ0,
    hMlyap,hδlyap,hClyap,hκlyap,hκlyap1,hδcan,hcommon,?_⟩
  intro Lstar ζentry hζentry
  let N0:=k+q+∑i : Fin (a+1),max (Pfull i).natDegree Bc.natDegree
  have hcut:=uniform_transition_initial_cutoffs scaleOrder N0 γ₁ aprior D R δ B hγ₁ hγ₁1 ha hD.le
    (zero_le_one.trans hR) hδ hBpos
  have hclock:=uniform_terminal_clock_failure_small scaleOrder γ₁ s γclock K (1/16) hγ₁ hγ₁1 hγs hK (by norm_num)
  have hApre:=uniform_burst_power_log_small scaleOrder 0 γ γ₁ hγγ₁ 1 zero_lt_one
  have hnorm:=uniform_terminal_original_entry ((a+1)+(k+1)) scaleOrder aprior A C v c R Cstate ρstate Y γclock γ₁
    ha hA hC.le hv.le hc (zero_le_one.trans hR) hCs.le hρs.le hρs1 hg0 hg1 hγ₁ hγ₁1 ζentry hζentry
  have hcanCut:=uniform_transition_initial_cutoffs scaleOrder N0 γ₁ aprior D R δcan B hγ₁ hγ₁1 ha hD.le
    (zero_le_one.trans hR) hδcan hBpos
  have hLstarCut:=uniform_burst_log_power_small scaleOrder 0 γ₁ hγ₁ hγ₁1 (c/(2*(|Lstar|+1))) (by positivity)
  filter_upwards [hcut,hclock,hApre,hnorm,hcrossscale,hcanCut,hLstarCut] with n hcut hclock hApre hnorm hcrossscale hcanCut hLstarCut
  intro F s₀ r w hI hs₀ hr hw N hmean hvar hhigh Uamp hUm hUmin
  let κ:=Real.log (Real.exp 1+(n:ℝ))
  let Λ:=κ^(2*scaleOrder)
  let J:=fun ω=>Uamp ω/κ^scaleOrder
  let T:=fun ω=>Nat.ceil (J ω*Λ)
  have hcuts (ω : Ω):=hcut (Uamp ω) (hUmin ω)
  have hκ : 1≤κ:=by
    dsimp [κ]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) n))
  have hΛ : 1≤Λ:=one_le_pow₀ hκ
  have hJ (ω : Ω) : 1≤J ω:=(hcuts ω).2.1
  have hJm : Measurable[F N] J:=hUm.div_const _
  have hTm : Measurable[F N] T:=by
    letI : MeasurableSpace Ω:=F N
    exact (hJm.mul_const Λ).nat_ceil
  have hJtail (ω : Ω) : K*(1+1/(γclock*s/2-1))/(J ω)^(γclock*s/2-1)≤1/16:=
    hclock (Uamp ω) (hUmin ω) (zero_lt_one.trans_le (hJ ω))
  obtain ⟨E,hE,hEP,hEB⟩:=hjoint F s₀ r w hI hs₀ hr hw N hmean hvar hhigh J hJm hJ hJtail T hTm
  intro ξ Cξ hCξ hξ
  refine ⟨E,hE,?_,?_⟩
  · norm_num at hEP ⊢
    exact hEP
  · intro ω hω
    let j:=J ω
    let L:=min (n:ℝ) j
    let run:=fun t=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (N+t)
    let M:=fun t=>Γᵀ*(run t).1.2*Γ
    let ec:=fun t=>coordinateVector (canonicalError p q (a+1) k truth (run t).1.1 Ac Bc S W hbij)
    let afull:=fun t=>actualFullExpandedState p q (a+1) k kernelDim truth Ac Bc Pfull cP Fmat cn Vk
      (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) t
    let qglobal:=polynomialFilter Bc (actualInputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))-
      polynomialFilter Ac (actualOutputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))
    let z:=fun t=>GramCov.linearNoiseRun Fmat cn (fun j (_ : Unit)=>w j ω) t ()
    intro hχ href hprior hV hinit htrace hnoiseinit Zprior
    let Z:=fun t=>Zprior+crossPrefix (fun t=>z t+ξ t ω)
      (fun t=>fun i : Fin (k+1)=>qglobal ((t:ℤ)-(i:ℤ))) t
    intro hZ0
    have hcutω:=hcuts ω
    have hj : 1≤j:=hJ ω
    have hj0 : 0<j:=zero_lt_one.trans_le hj
    have hL : 1≤L:=hcutω.2.2.1
    have hRJ : R≤j*Λ:=hcutω.2.2.2.1
    have hDL : D≤aprior*L/2:=hcutω.2.2.2.2.1
    have hsmall : B*(κ+R+2*Λ)/L<δ^2:=hcutω.2.2.2.2.2.1
    have hN0 : N0≤T ω:=hcutω.2.2.2.2.2.2
    have hceil:=transition_ceil_horizon j Λ (by nlinarith only [hj,hΛ])
    have hTlo : j*Λ≤(T ω:ℝ):=hceil.1
    have hThi : (T ω:ℝ)≤2*j*Λ:=hceil.2.1
    have hphysical0:=actual_full_state_physical_history_bound p q (a+1) k kernelDim truth Ac Bc Pfull cP Fmat cn Vk
      (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N
    have hphysical : GuoBursts.physicalHistorySquare p q (run 0)≤A*j*(2*Λ):=by
      have hm:=mul_nonneg (mul_nonneg hA hj0.le) (zero_le_one.trans hΛ)
      simpa only [run,Nat.add_zero] using hphysical0.trans (hinit.trans (by nlinarith only [hm]))
    have hData:=hEB ω hω κ (2*Λ) L j (zero_le_one.trans hκ) (by linarith only [hΛ]) hL hj0.le
      (hRJ.trans (by nlinarith only [show 0≤j*Λ by positivity])) hDL (by nlinarith only [hThi])
      hphysical hχ href hprior hV hsmall
    have htimek : k≤T ω:=by dsimp only [N0] at hN0;omega
    have htimeq : q≤T ω:=by dsimp only [N0] at hN0;omega
    have htimedeg (i : Fin (a+1)) : max (Pfull i).natDegree Bc.natDegree≤T ω:=by
      have hs : max (Pfull i).natDegree Bc.natDegree≤∑j : Fin (a+1),max (Pfull j).natDegree Bc.natDegree:=
        Finset.single_le_sum (f:=fun j : Fin (a+1)=>max (Pfull j).natDegree Bc.natDegree)
          (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
      dsimp only [N0] at hN0
      omega
    have hend:=hData.2.1 htimek htimeq htimedeg
    have hMpos (t : ℕ) : (M t).PosDef:=source_closed_coordinate_positive p q (a+1) k truth Ac Bc S W hbij
      (s₀ ω) (hI ω) (fun j=>r j ω) (fun j=>w j ω) (N+t)
    have hmono : M 0≤M (T ω):=by
      simpa only [M,run,Nat.add_zero] using source_global_coordinate_information_mono p q (a+1) k truth Ac Bc S W
        (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N (T ω)
    have hpriororder : (aprior*L) • (1:Mat ((a+1)+(k+1)))≤M 0:=
      anisotropic_information_scalar_order (M 0) P (hMpos 0).posSemidef aprior L j ha.le
        (zero_le_one.trans hL) hj0.le hprior
    have hsand:=(hData.1 (T ω) le_rfl).2.2.2.2.2.2.2
    have hupper : ∀x : Vec ((a+1)+(k+1)),x ⬝ᵥ(M (T ω)*ᵥx)≤
        (1+2*C*Λ)*(x ⬝ᵥ(M 0*ᵥx))+2*C*((T ω:ℝ)+R)*‖WithLp.toLp 2 x‖^2:=by
      intro x
      have hh:=(hsand x).2
      have he : 0≤C*((T ω:ℝ)+R)*‖WithLp.toLp 2 x‖^2:=by positivity
      nlinarith only [hh,he]
    have hentry:=hnorm (Uamp ω) (hUmin ω) (M 0) (M (T ω)) (ec (T ω)) (T ω)
      ‖WithLp.toLp 2 (afull N)‖ ‖WithLp.toLp 2 (afull (N+T ω))‖ hj (hMpos 0) (hMpos (T ω))
      hmono hRJ hTlo hThi hpriororder htrace hupper (fun x=>(hsand x).1)
      (hData.1 (T ω) le_rfl).2.2.2.2.1 (norm_nonneg _) (norm_nonneg _) hinit hend
    have hweak:=actual_full_state_weak_history_bound p q (a+1) k kernelDim truth Ac Bc Pfull cP Fmat cn Vk
      (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N
    have hweakbudget : ‖WithLp.toLp 2 (weakEndState qglobal N k)‖^2≤A*j*(2*Λ):=by
      have hm : 0≤A*j*Λ:=by positivity
      exact hweak.trans (hinit.trans (by nlinarith only [hm]))
    have hpre : (n:ℝ)^γ≤j*Λ:=by
      have hh : (n:ℝ)^γ≤j:=by simpa only [pow_zero,mul_one,one_mul] using hApre (Uamp ω) (hUmin ω)
      exact hh.trans (by nlinarith only [mul_nonneg hj0.le (sub_nonneg.mpr hΛ)])
    let Δ:=B*(κ+R+2*Λ)/L
    have hΔ : 0≤Δ:=by dsimp [Δ];positivity
    have hΔbound : Δ≤(2*B)*(κ+R+Λ)/L:=by
      apply div_le_div_of_nonneg_right ?_ (zero_le_one.trans hL)
      have hh : 0≤B*(κ+R):=by positivity
      nlinarith only [hh]
    have hcross:=hData.2.2 hweakbudget (fun t=>ξ t ω) (Cξ ω) ((n:ℝ)^γ) (hCξ ω)
      (Real.rpow_nonneg (Nat.cast_nonneg n) γ) (by nlinarith only [hpre,show 0≤j*Λ by positivity]) (fun t=>hξ t ω) hnoiseinit Zprior
    have hcrossstandard : ‖GramCov.euclideanOperator (Z (N+T ω))‖^2≤
        4*‖GramCov.euclideanOperator (Z N)‖^2+4*((((a+1)*(k+1)):ℕ):ℝ)*(2*Kcross)*j*Λ+
          4*((((a+1)*(k+1)):ℕ):ℝ)*(2*Kcross)^2*(n:ℝ)^γ*j*Λ+
            16*((((a+1)*(k+1)):ℕ):ℝ)*(2*Kcross)^2*Δ*j^2*Λ^2:=by
      have hh : 0≤((((a+1)*(k+1)):ℕ):ℝ)*Kcross^2*(n:ℝ)^γ*j*Λ:=by positivity
      change _≤_ at hcross
      nlinarith only [hcross,hh]
    have hZsmall:=hcrossscale (Uamp ω) (hUmin ω) Δ (‖GramCov.euclideanOperator (Z N)‖^2)
      (‖GramCov.euclideanOperator (Z (N+T ω))‖^2) hj hΔ hΔbound hZ0 hcrossstandard
    have hcanSmall : B*(κ+R+2*Λ)/L<δcan^2:= (hcanCut (Uamp ω) (hUmin ω)).2.2.2.2.2.1
    have hcanonical (t : ℕ) (ht : t≤T ω) : ‖WithLp.toLp 2 (ec t)‖<δcan:=by
      have hh:=(hData.1 t ht).2.1
      have hn:=norm_nonneg (WithLp.toLp 2 (ec t))
      nlinarith only [hh,hcanSmall,hδcan,hn]
    have hphysical (t : ℕ) (ht : t≤T ω) : ‖WithLp.toLp 2 ((run t).1.1-truth)‖≤δlyap:=by
      have hh:=GramCov.Nonexit.source_canonical_error_physical_bound p q (a+1) k truth (run t).1.1 Ac Bc S W hbij
      have hm:=mul_le_mul_of_nonneg_left (hcanonical t ht).le (norm_nonneg (GramCov.euclideanOperator Γ))
      have hr : ‖GramCov.euclideanOperator Γ‖*δcan≤δlyap:=by
        dsimp only [δcan]
        rw [←mul_div_assoc]
        apply (div_le_iff₀ (by positivity : 0<‖GramCov.euclideanOperator Γ‖+1)).mpr
        nlinarith only [hδlyap]
      exact hh.trans (hm.trans hr)
    have hMt:=(hMpos (T ω)).isHermitian
    let ell:=smallestEigenvalue (show 0<(a+1)+(k+1) by omega) (M (T ω)) hMt
    have hLe : c*j/2≤ell:=smallest_eigenvalue_quadratic_lower _ (M (T ω)) hMt (c*j/2) hentry.1
    have hLstar : Lstar≤c*j/2:=by
      have hh:=hLstarCut (Uamp ω) (hUmin ω)
      have hhalf : 1≤(c/(2*(|Lstar|+1)))*L:=by simpa only [pow_zero] using hh
      have hh' : 1≤(c/(2*(|Lstar|+1)))*j:=hhalf.trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
      have hm:=mul_le_mul_of_nonneg_right hh' (by positivity : 0≤2*(|Lstar|+1))
      have he : (c/(2*(|Lstar|+1))*j)*(2*(|Lstar|+1))=c*j:=by field_simp
      rw [one_mul,he] at hm
      linarith only [hm,le_abs_self Lstar]
    have hVnon : 0≤ec (T ω) ⬝ᵥ(M (T ω)*ᵥec (T ω)):=(hMpos (T ω)).posSemidef.2 _
    have hbudget:=GramCov.GlobalActual.source_entry_budget_antitone
      (ec (T ω) ⬝ᵥ(M (T ω)*ᵥec (T ω))+‖WithLp.toLp 2 (afull (N+T ω))‖^2)
      (1+‖GramCov.euclideanOperator (M (T ω))‖) (c*j/2) ell
      (add_nonneg hVnon (sq_nonneg _)) (by positivity) (by positivity) hLe
    refine ⟨?_,hentry.1,hLstar.trans hLe,hbudget.trans hentry.2,?_⟩
    · intro t ht
      exact ⟨lt_min (hData.1 t ht).1 (hcanonical t ht),(hData.1 t ht).2.2.1,hphysical t ht⟩
    · have hd : 0<c*j/2:=by positivity
      have hn:=norm_nonneg (GramCov.euclideanOperator (Z (N+T ω)))
      have hs : ‖GramCov.euclideanOperator (Z (N+T ω))‖≤c*j/2:=by nlinarith only [hZsmall,hd,hn]
      exact hs.trans hLe

end GramCov.FrozenTracking
