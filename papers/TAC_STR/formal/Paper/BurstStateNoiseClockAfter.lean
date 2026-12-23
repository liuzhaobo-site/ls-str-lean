import Paper.BurstFullStateEndpoint
import Paper.BurstNoiseClockAfter
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ProbabilityTheory ENNReal BigOperators Topology
namespace GramCov.FrozenTracking
open GramCov.LocalEnergy GramCov.GrowthState GramCov.SourceWeak GramCov.RecordMeasure
  GramCov.CanonicalNoise Paper002.Moment.BurstWindow
-- latex/main.tex:1034-1038. This proves an alternative actual terminal-state event, not the displayed intermediate conditional expectation.
theorem source_full_state_noise_clock_event_after (p q m k a : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X]) (hAc : Ac.coeff 0=0) (hA : Ac.natDegree≤p) (hBc : Bc.natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z Bc≠0)
    (P : Fin (m+1) → ℝ[X]) (cP : Fin (m+1) → ℕ → ℝ)
    (hcP : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(P i:PowerSeries ℝ))
    (b : Vec (m+1)) (hpoly : Polynomial.ofFn (m+1) b=Bc)
    (U : GramCov.RLS.Mat (m+1)) (hU : IsUnit U)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ)
    (hker : ∀i : Fin a,∀j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(fun d=>V d i)=0) :
    let Fmat:=conjugateState U (companionMatrix b)
    let c:=U*ᵥinputImpulse b
    ∃δ C ρ : ℝ,0<δ ∧ 0<C ∧ 0<ρ ∧ ρ<1 ∧
      ∀(s γ K Y : ℝ),2<s → 1<γ*s/2 → 0≤γ → 0≤K → 0≤Y →
      ∀{Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ),
      (∀j,Measurable[F (j+1)] (w j)) →
      ∀N : ℕ,(∀j,N≤j → positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]
        fun _=>ENNReal.ofReal K) →
      ∀(J : Ω → ℝ),Measurable[F N] J → (∀ω,1≤J ω) →
      ∃G : Set Ω,MeasurableSet G ∧
        ((fun ω=>1-K*(1+1/(γ*s/2-1))/(J ω)^(γ*s/2-1))≤ᵐ[μ]
          μ[G.indicator (fun _=>(1:ℝ))|F N]) ∧
        ∀ω∈G,∀(s₀ : ClosedState p q) (r : ℕ → ℝ) (T : ℕ),
        (∀j<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r (fun j=>w j ω) (N+j))≠0) →
        (∀j<T,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r (fun j=>w j ω) (N+j)).1.1-truth)‖≤δ) →
        (∀j<T,|r (N+j)|≤Y) → k≤T → q≤T →
        (∀i,max (P i).natDegree Bc.natDegree≤T) →
        ‖WithLp.toLp 2 (actualFullExpandedState p q (m+1) k a truth Ac Bc P cP Fmat c V
          s₀ r (fun j=>w j ω) (N+T))‖≤
          C*ρ^T*‖WithLp.toLp 2 (actualFullExpandedState p q (m+1) k a truth Ac Bc P cP Fmat c V
            s₀ r (fun j=>w j ω) N)‖+C*Real.sqrt (Y^2+(J ω+(T:ℝ))^γ) := by
  dsimp only
  obtain ⟨δ,C,ρ,hδ,hC,hρ,hρ1,hbound⟩:=source_full_state_endpoint p q m k a truth hB
    Ac Bc hAc hA hBc hmin P cP hcP b hpoly U hU V hker
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro s γ K Y hs hγ hγ0 hK hY Ω mΩ μ hμ F w hw N hhigh J hJm hJ
  obtain ⟨G,hG,hprob,hnoise⟩:=source_future_noise_clock_event_after s γ K hs hγ hK μ F w hw N hhigh J hJm hJ
  refine ⟨G,hG,hprob,?_⟩
  intro ω hω s₀ r T hgain hclose hr hk hq hdeg
  exact hbound s₀ r (fun j=>w j ω) N T (Real.sqrt (Y^2+(J ω+(T:ℝ))^γ))
    (Real.sqrt_nonneg _) hgain hclose
    (future_noise_clock_forcing_bound γ Y hγ0 hY w r N T J ω (hJ ω) (hnoise ω hω) hr)
    hk hq hdeg

end GramCov.FrozenTracking
