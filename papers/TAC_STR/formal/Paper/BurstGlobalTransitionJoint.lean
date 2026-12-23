import Paper.BurstGlobalTransitionCross
import Paper.BurstStateNoiseClockAfter
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal MatrixOrder
namespace GramCov.FrozenTracking
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.GrowthState
  GramCov.CanonicalNoise Paper002.Moment.BurstWindow
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
-- latex/main.tex:995-1055. The same original full state and Z share one event with conditional failure budget 4eta.
theorem source_global_transition_joint_event (p q a k : ℕ)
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
    (aprior A Y v s K η : ℝ) (ha : 0<aprior) (hA : 0≤A)
    (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hη : 0<η) (hY : 0≤Y) (hγs : 1<γclock*s/2) :
    let Fmat:=conjugateState U (companionMatrix b)
    let cn:=U*ᵥinputImpulse b
    let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat ((a+1)+(k+1)):=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∃ (cD : ℕ → ℝ) (δ δphysical Cstate ρstate c C B D R Cφ Kcross : ℝ),Summable (fun j=>|cD j|) ∧
      (Dpoly:PowerSeries ℝ)*PowerSeries.mk cD=1 ∧ 0<Kcross ∧ 0<δphysical ∧ 0<Cstate ∧ 0<ρstate ∧ ρstate<1 ∧ 0<δ ∧ 0<c ∧ 0<C ∧ 0<B ∧ 0<D ∧ 1≤R ∧ 0<Cφ ∧
      ∀ (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (r w : ℕ → Ω → ℝ),
      (∀ ω,(s₀ ω).1.2.PosDef) → Measurable[F 0] s₀ →
      (∀ n,Measurable[F 0] (r n)) → (∀ n,Measurable[F (n+1)] (w n)) → ∀N : ℕ,
      (∀ n,N≤n → μ[w n|F n]=ᵐ[μ]fun _=>0) →
      (∀ n,N≤n → μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>v) →
      (∀ n,N≤n → positiveConditionalMoment (F n) μ (fun ω=>ENNReal.ofReal (|w n ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K) →
      ∀(Jclock : Ω → ℝ),Measurable[F N] Jclock → (∀ω,1≤Jclock ω) →
      (∀ω,K*(1+1/(γclock*s/2-1))/(Jclock ω)^(γclock*s/2-1)≤η) →
      ∀(T : Ω → ℕ),Measurable[F N] T → ∃ E : Set Ω,MeasurableSet E ∧
        ((fun _=>1-4*η)≤ᵐ[μ]μ[E.indicator (fun _=>(1:ℝ))|F N]) ∧
        ∀ ω∈E,∀ (κ Λ L J : ℝ),
        0≤κ → 1≤Λ → 1≤L → 0≤J → R≤J*Λ → D≤aprior*L/2 → ((T ω):ℝ)≤J*Λ →
        GuoBursts.physicalHistorySquare p q (Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N)≤A*J*Λ →
        let run:=fun j=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (N+j)
        let θ:=fun j=>(run j).1.1
        let M₀:=Γᵀ*(run 0).1.2*Γ
        let M:=fun j=>Γᵀ*(run j).1.2*Γ
        let ec:=fun j=>coordinateVector (canonicalError p q (a+1) k truth (run j).1.1 Ac Bc S W hbij)
        ‖WithLp.toLp 2 (actualFullKernelState p q ((a+1)+(k+1)) truth (Γ*(1-P))
          (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N)‖^2≤A*L →
        (∀ j<(T ω),|r (N+j) ω|≤Y) →
        (∀ x : Vec ((a+1)+(k+1)),aprior*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2 (P*ᵥx)‖^2)≤x ⬝ᵥ(M₀*ᵥx)) →
        ec 0 ⬝ᵥ(M₀*ᵥec 0)≤A*κ → B*(κ+R+Λ)/L<δ^2 →
        (∀ t≤(T ω),‖WithLp.toLp 2 (ec t)‖<δ ∧
          ‖WithLp.toLp 2 (ec t)‖^2≤B*(κ+R+Λ)/L ∧
          Paper002.closedGain p q (run t)≠0 ∧
          ‖WithLp.toLp 2 ((run t).1.1-truth)‖≤δphysical ∧
          ec t ⬝ᵥ(M t*ᵥec t)≤(2*(v+1))*(A*κ+R+Real.log ((M t).det/M₀.det)) ∧
          (∑j∈Finset.range t,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth (s₀ ω)
            (fun j=>r j ω) (fun j=>w j ω) (N+j))‖^2)≤Cφ*J*Λ ∧
          (∑j∈Finset.range t,(w (N+j) ω)^2)≤D*((t:ℝ)+1) ∧
          ∀ x : Vec ((a+1)+(k+1)),
            c*(L+(t:ℝ)/Λ)*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M t*ᵥx) ∧
            x ⬝ᵥ(M t*ᵥx)≤(1+C*Λ)*(x ⬝ᵥ(M₀*ᵥx))+C*((t:ℝ)+R)*‖WithLp.toLp 2 x‖^2) ∧

        (k≤T ω → q≤T ω → (∀i,max (Pfull i).natDegree Bc.natDegree≤T ω) →
          ‖WithLp.toLp 2 (actualFullExpandedState p q (a+1) k kernelDim truth Ac Bc Pfull cP Fmat cn Vk
            (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (N+T ω))‖≤
            Cstate*ρstate^(T ω)*‖WithLp.toLp 2 (actualFullExpandedState p q (a+1) k kernelDim truth Ac Bc Pfull cP Fmat cn Vk
              (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N)‖+
                Cstate*Real.sqrt (Y^2+(Jclock ω+(T ω:ℝ))^γclock)) ∧
        let qglobal:=polynomialFilter Bc (actualInputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))-
          polynomialFilter Ac (actualOutputSignal p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))
        ‖WithLp.toLp 2 (weakEndState qglobal N k)‖^2≤A*J*Λ →
        ∀(ξ : ℕ → Vec (a+1)) (Cξ Apre : ℝ),0≤Cξ → 0≤Apre → Apre≤J*Λ →
        (∀j,‖WithLp.toLp 2 (ξ j)‖≤Cξ*τ^j) →
        let z:=fun j=>GramCov.linearNoiseRun Fmat cn (fun j (_ : Unit)=>w j ω) j ()
        ‖WithLp.toLp 2 (z N)‖^2+Cξ^2*τ^(2*N)≤A*Apre →
        ∀Zprior : Matrix (Fin (a+1)) (Fin (k+1)) ℝ,
        let Z:=fun n=>Zprior+crossPrefix (fun t=>z t+ξ t)
          (fun t=>fun i : Fin (k+1)=>qglobal ((t:ℤ)-(i:ℤ))) n
        ‖GramCov.euclideanOperator (Z (N+T ω))‖^2≤
          4*‖GramCov.euclideanOperator (Z N)‖^2+4*(((a+1)*(k+1):ℕ):ℝ)*Kcross*J*Λ+
            4*(((a+1)*(k+1):ℕ):ℝ)*Kcross^2*Apre*J*Λ+16*(((a+1)*(k+1):ℕ):ℝ)*Kcross^2*
              (B*(κ+R+Λ)/L)*J^2*Λ^2 := by
  dsimp only
  let Fmat:=conjugateState U (companionMatrix b)
  let cn:=U*ᵥinputImpulse b
  have hbmin : ∀z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (a+1) b).map Complex.ofRealHom).eval z≠0:=by
    intro z hz
    simpa only [hpoly,Polynomial.eval_map,Polynomial.aeval_def] using hmin z hz
  obtain ⟨Cn,ρn,hCn,hρn,hρn1,hcomp⟩:=companion_norm_geometric b hbmin
  obtain ⟨Ch,hCh,hconj⟩:=conjugate_norm_geometric (companionMatrix b) U hU Cn ρn hCn hρn hρn1 hcomp
  have hcn : ∀i,Summable (fun j=>|((Fmat^j)*ᵥcn) i|):=by
    intro i
    have hh:=transformed_impulse_summable (fun j : ℕ=>(companionMatrix b)^j*ᵥinputImpulse b)
      (companion_impulse_summable b hbmin) U i
    simpa only [Fmat,cn,conjugate_power U (companionMatrix b) hU] using hh
  obtain ⟨δphysical,Cstate,ρstate,hδp,hCs,hρs,hρs1,hclock⟩:=source_full_state_noise_clock_event_after
    p q a k kernelDim truth hB Ac Bc hAc hAdeg hBdeg hmin Pfull cP hcP b hpoly U hU Vk hker
  obtain ⟨cD,δ,c,C,B,D,R,Cφ,Kcross,hcD,hinv,hKcross,hδ,hc,hC,hBpos,hD,hR,hCφ,hbound⟩:=
    source_global_transition_cross_event (μ:=μ) p q (a+1) k e truth hB Ac Bc S W hbij hAc Dpoly hmodelA hmodelB
      hDpoly hdk (a+1) Fmat cn hcn Ch ρn τ hCh.le hρn.le hρn1 hτ hτ1 hconj
      aprior A Y v s K η ha hA hv hs hs4 hK hη hY δphysical hδp
  refine ⟨cD,δ,δphysical,Cstate,ρstate,c,C,B,D,R,Cφ,Kcross,hcD,hinv,hKcross,
    hδp,hCs,hρs,hρs1,hδ,hc,hC,hBpos,hD,hR,hCφ,?_⟩
  intro F s₀ r w hI hs₀ hr hw N hmean hvar hhigh Jclock hJm hJ hJtail T hTm
  obtain ⟨E,hE,hEP,hEB⟩:=hbound F s₀ r w hI hs₀ hr hw N hmean hvar hhigh T hTm
  obtain ⟨H,hH,hHP,hHB⟩:=hclock s γclock K Y hs hγs hg0 hK hY μ F w hw N hhigh Jclock hJm hJ
  have hHη : (fun _=>1-η)≤ᵐ[μ]μ[H.indicator (fun _=>(1:ℝ))|F N]:=by
    filter_upwards [hHP] with ω hω
    have hh:=hJtail ω
    linarith only [hω,hh]
  refine ⟨E∩H,hE.inter hH,?_,?_⟩
  · have hp:=conditional_intersection_variable_lower μ (F N) (F.le N) E H hE hH
      (fun _=>3*η) (fun _=>η) hEP hHη
    convert hp using 1 <;> ext ω <;> ring
  · intro ω hω κ Λ L J hκ hΛ hL hJ0 hRJ hDL hTJ hphysical hχ href hprior hV hsmall
    have hh:=hEB ω hω.1 κ Λ L J hκ hΛ hL hJ0 hRJ hDL hTJ hphysical hχ href hprior hV hsmall
    refine ⟨hh.1,?_,hh.2⟩
    intro hk hq hdeg
    exact hHB ω hω.2 (s₀ ω) (fun j=>r j ω) (T ω)
      (fun j hj=>(hh.1 j hj.le).2.2.1)
      (fun j hj=>(hh.1 j hj.le).2.2.2.1) href hk hq hdeg

end GramCov.FrozenTracking
