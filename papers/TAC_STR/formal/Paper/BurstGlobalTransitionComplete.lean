import Paper.BurstClosedTransitionComplete
import Paper.BurstRestartModel
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal MatrixOrder
namespace GramCov.FrozenTracking
open GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.GrowthState Paper002.Moment.BurstWindow
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
-- latex/main.tex:995-1038. Same original global N history, and noise moments required only after N.
theorem source_global_transition_complete_probability (p q m k : ℕ)
    (e : Fin (m+(k+1)) ≃ Fin (p+(q+1))) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (a A Y v s K η : ℝ) (ha : 0<a) (hA : 0≤A)
    (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hη : 0<η) (hY : 0≤Y) (δphysical : ℝ) (hδphysical : 0<δphysical) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat (m+(k+1)):=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∃ δ c C B D R Cφ : ℝ,0<δ ∧ 0<c ∧ 0<C ∧ 0<B ∧ 0<D ∧ 1≤R ∧ 0<Cφ ∧
      ∀ (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (r w : ℕ → Ω → ℝ),
      (∀ ω,(s₀ ω).1.2.PosDef) → Measurable[F 0] s₀ →
      (∀ n,Measurable[F 0] (r n)) → (∀ n,Measurable[F (n+1)] (w n)) → ∀N : ℕ,
      (∀ n,N≤n → μ[w n|F n]=ᵐ[μ]fun _=>0) →
      (∀ n,N≤n → μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>v) →
      (∀ n,N≤n → positiveConditionalMoment (F n) μ (fun ω=>ENNReal.ofReal (|w n ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K) →
      ∃ E : Set Ω,MeasurableSet E ∧
        ((fun _=>1-2*η)≤ᵐ[μ]μ[E.indicator (fun _=>(1:ℝ))|F N]) ∧
        ∀ ω∈E,∀ (T : ℕ) (κ Λ L J : ℝ),
        0≤κ → 1≤Λ → 1≤L → 0≤J → R≤J*Λ → D≤a*L/2 → (T:ℝ)≤J*Λ →
        GuoBursts.physicalHistorySquare p q (Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N)≤A*J*Λ →
        let run:=fun j=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (N+j)
        let θ:=fun j=>(run j).1.1
        let M₀:=Γᵀ*(run 0).1.2*Γ
        let M:=fun j=>Γᵀ*(run j).1.2*Γ
        let ec:=fun j=>coordinateVector (canonicalError p q m k truth (run j).1.1 Ac Bc S W hbij)
        ‖WithLp.toLp 2 (actualFullKernelState p q (m+(k+1)) truth (Γ*(1-P))
          (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N)‖^2≤A*L →
        (∀ j<T,|r (N+j) ω|≤Y) →
        (∀ x : Vec (m+(k+1)),a*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2 (P*ᵥx)‖^2)≤x ⬝ᵥ(M₀*ᵥx)) →
        ec 0 ⬝ᵥ(M₀*ᵥec 0)≤A*κ → B*(κ+R+Λ)/L<δ^2 →
        ∀ t≤T,‖WithLp.toLp 2 (ec t)‖<δ ∧
          ‖WithLp.toLp 2 (ec t)‖^2≤B*(κ+R+Λ)/L ∧
          Paper002.closedGain p q (run t)≠0 ∧
          ‖WithLp.toLp 2 ((run t).1.1-truth)‖≤δphysical ∧
          ec t ⬝ᵥ(M t*ᵥec t)≤(2*(v+1))*(A*κ+R+Real.log ((M t).det/M₀.det)) ∧
          (∑j∈Finset.range t,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth (s₀ ω)
            (fun j=>r j ω) (fun j=>w j ω) (N+j))‖^2)≤Cφ*J*Λ ∧
          (∑j∈Finset.range t,(w (N+j) ω)^2)≤D*((t:ℝ)+1) ∧
          ∀ x : Vec (m+(k+1)),
            c*(L+(t:ℝ)/Λ)*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M t*ᵥx) ∧
            x ⬝ᵥ(M t*ᵥx)≤(1+C*Λ)*(x ⬝ᵥ(M₀*ᵥx))+C*((t:ℝ)+R)*‖WithLp.toLp 2 x‖^2 := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P : Mat (m+(k+1)):=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  obtain ⟨δ,c,C,B,D,R,Cφ,hδ,hc,hC,hBpos,hD,hR,hCφ,hbound⟩:=
    source_closed_transition_complete_probability (μ:=μ) p q m k e truth hB Ac Bc S W hbij
      a A Y v s K η ha hA hv hs hs4 hK hη hY δphysical hδphysical
  refine ⟨δ,c,C,B,D,R,Cφ,hδ,hc,hC,hBpos,hD,hR,hCφ,?_⟩
  intro F s₀ r w hI hs₀ hr hw N hmean hvar hhigh
  let FN:=GramCov.shiftedFiltration F N
  let sN:=fun ω=>actualRestartPastState p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N
  let rN:=fun j=>r (N+j)
  let wN:=fun j=>w (N+j)
  have hIN (ω : Ω) : (sN ω).1.2.PosDef:=
    Paper002.closed_information_positive p q truth (s₀ ω) (hI ω) (fun j=>r j ω) (fun j=>w j ω) N
  have hsN : Measurable[FN 0] sN:=by
    simpa only [FN,GramCov.shiftedFiltration,Nat.add_zero] using
      actual_restart_past_state_measurable F p q truth s₀ hs₀ r w hr hw N
  have hrN (j : ℕ) : Measurable[FN 0] (rN j):=by
    exact (hr (N+j)).mono (F.mono (Nat.zero_le N)) le_rfl
  have hwN (j : ℕ) : Measurable[FN (j+1)] (wN j):=by
    simpa only [FN,wN,GramCov.shiftedFiltration,Nat.add_assoc] using hw (N+j)
  have hmN (j : ℕ) : μ[wN j|FN j]=ᵐ[μ]fun _=>0:=hmean (N+j) (by omega)
  have hvN (j : ℕ) : μ[(fun ω=>wN j ω^2)|FN j]=ᵐ[μ]fun _=>v:=hvar (N+j) (by omega)
  have hhN (j : ℕ) : positiveConditionalMoment (FN j) μ (fun ω=>ENNReal.ofReal (|wN j ω|^s))≤ᵐ[μ]
      fun _=>ENNReal.ofReal K:=hhigh (N+j) (by omega)
  obtain ⟨E,hE,hprob,hEbound⟩:=hbound FN sN rN wN hIN hsN hrN hwN hmN hvN hhN
  refine ⟨E,hE,?_,?_⟩
  · simpa only [FN,GramCov.shiftedFiltration,Nat.add_zero] using hprob
  · intro ω hω T κ Λ L J hκ hΛ hL hJ hRJ hDL hTJ hphysical
    intro hχ href hprior hV hsmall t ht
    have hsobs (j : ℕ):=actual_restart_run_same_observed p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N j
    have hfirst (j : ℕ) : (Paper002.closedRun p q truth (sN ω) (fun j=>rN j ω) (fun j=>wN j ω) j).1=
        (Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (N+j)).1:=(hsobs j).1
    have htraj (j : ℕ) : Paper002.closedTrajectory p q truth (sN ω) (fun j=>rN j ω) (fun j=>wN j ω) j=
        Paper002.closedTrajectory p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (N+j):=
      same_observed_phi p q _ _ (hsobs j) (r (N+j) ω)
    have hphy : GuoBursts.physicalHistorySquare p q (sN ω)≤A*J*Λ:=by
      rw [show sN ω=actualRestartPastState p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N by rfl,
        actual_restart_physical_history]
      exact hphysical
    have hχlocal : ‖WithLp.toLp 2 (plantKernelBoundaryState p q (m+(k+1)) truth
        (Γ*(1-P))
        (varyingOutputSignal p q truth (fun j=>(Paper002.closedRun p q truth (sN ω) (fun j=>rN j ω) (fun j=>wN j ω) j).1.1)
          (sN ω) (fun j=>rN j ω) (fun j=>wN j ω))
        (varyingInputSignal p q truth (fun j=>(Paper002.closedRun p q truth (sN ω) (fun j=>rN j ω) (fun j=>wN j ω) j).1.1)
          (sN ω) (fun j=>rN j ω) (fun j=>wN j ω)) (fun j=>wN j ω) 0)‖^2≤A*L:=by
      rw [actual_restart_kernel_state]
      exact hχ
    have hVlocal : coordinateVector (canonicalError p q m k truth (sN ω).1.1 Ac Bc S W hbij) ⬝ᵥ
        ((sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*(sN ω).1.2*sourceCoordinateMatrix p q m k Ac Bc S W)*ᵥ
          coordinateVector (canonicalError p q m k truth (sN ω).1.1 Ac Bc S W hbij)≤A*κ:=by
      simpa only [sN,actualRestartPastState,signalPastState,Nat.add_zero] using hV
    have hpriorlocal : ∀x : Vec (m+(k+1)),a*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2
        (P*ᵥx)‖^2)≤
          x ⬝ᵥ((sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*(sN ω).1.2*sourceCoordinateMatrix p q m k Ac Bc S W)*ᵥx:=by
      simpa only [sN,actualRestartPastState,signalPastState,Nat.add_zero] using hprior
    have hh:=hEbound ω hω T κ Λ L J hκ hΛ hL hJ hRJ hDL hTJ hphy hχlocal href hpriorlocal
      (by simpa only [Paper002.closedRun] using hVlocal) hsmall t ht
    have hg : Paper002.closedGain p q (Paper002.closedRun p q truth (sN ω) (fun j=>rN j ω) (fun j=>wN j ω) t)=
        Paper002.closedGain p q (Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (N+t)):=by
      unfold Paper002.closedGain
      exact congrArg (fun a=>a.1 (Fin.natAdd p 0)) (hfirst t)
    have hM0 : (sN ω).1.2=(Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N).1.2:=rfl
    rw [hg] at hh
    simpa only [hfirst,htraj,hM0,wN,Nat.add_zero] using hh

end GramCov.FrozenTracking
