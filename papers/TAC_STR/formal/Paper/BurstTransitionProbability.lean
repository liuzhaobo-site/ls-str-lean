import Paper.BurstTransitionPath
import Paper.BurstPlantFutureProbability
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Matrix Polynomial Paper002 Paper002.Moment MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory ENNReal
namespace GramCov.FrozenTracking
open GramCov.GrowthState GramCov.SourceWeak Paper002.Moment.BurstWindow FirStoppedScore GuoGlobal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- latex/main.tex:1003-1024. The same future noise event supplies C.3 and the actual C.4-to-C.5 path application.
-- Uniform deterministic K is the explicit localized/replaced-noise premise, not an extra original paper assumption.
theorem source_transition_sandwich_event (p q m : ℕ) (e : Fin m ≃ Fin (p+(q+1)))
    (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (hΓ : Function.Injective (fun x : Vec m=>Γ*ᵥx))
    (a A Y v s K η : ℝ) (ha : 0<a) (hA : 0≤A)
    (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hη : 0<η) :
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∃ δ c C D : ℝ,0<δ ∧ 0<c ∧ 0<C ∧ 0<D ∧
      ∀ (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ),
      (∀ n,Measurable[F (n+1)] (w n)) →
      (∀ n,μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>v) →
      (∀ n,μ[w n|F n]=ᵐ[μ]fun _=>0) →
      (∀ n,positiveConditionalMoment (F n) μ (fun ω=>ENNReal.ofReal (|w n ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K) →
      ∀ N : ℕ,∃ E : Set Ω,MeasurableSet E ∧
        ((fun _=>1-η)≤ᵐ[μ]μ[E.indicator (fun _=>(1:ℝ))|F N]) ∧
        ∀ ω∈E,∀ (θ : ℕ → Vec (p+(q+1))) (s₀ : ClosedState p q) (r : ℕ → ℝ)
          (M₀ : Mat m) (T : ℕ) (L J Λ : ℝ),
        0≤L → 0≤J → 1≤Λ → 1≤J*Λ → D≤a*L/2 →
        GuoBursts.physicalHistorySquare p q s₀≤A*J*Λ →
        ‖WithLp.toLp 2 (plantKernelBoundaryState p q m truth (Γ*(1-P))
          (varyingOutputSignal p q truth θ s₀ r (fun j=>w (N+j) ω))
          (varyingInputSignal p q truth θ s₀ r (fun j=>w (N+j) ω)) (fun j=>w (N+j) ω) 0)‖^2≤A*L →
        (∀ j<T,θ j (Fin.natAdd p 0)≠0) →
        (∀ j<T,‖WithLp.toLp 2 (θ j-truth)‖≤δ) → (∀ j<T,|r j|≤Y) →
        (∀ x : Vec m,a*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2 (P*ᵥx)‖^2)≤x ⬝ᵥ(M₀*ᵥx)) →
        let φ:=fun j=>Γᵀ*ᵥfinitePhi p q (θ j)
          (historyRun p q truth θ (closedHistory p q s₀) r (fun j=>w (N+j) ω) j) (r j)
        ∀ t≤T,(t:ℝ)≤J*Λ → ∀ x : Vec m,
          c*(L+(t:ℝ)/Λ)*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(information M₀ φ t*ᵥx) ∧
          x ⬝ᵥ(information M₀ φ t*ᵥx)≤
            (1+C*Λ)*(x ⬝ᵥ(M₀*ᵥx))+C*((t:ℝ)+1)*‖WithLp.toLp 2 x‖^2 := by
  dsimp only
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  have hP:=(pulled_projection_properties e (rangeProjection G hG)
    (range_projection_symmetric G hG) (range_projection_idempotent G hG))
  have hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0 := by
    intro z hz
    simpa only [Polynomial.eval_map,Polynomial.aeval_def,trueInputCoefficients,input_polynomial_ofFn] using hB z hz
  obtain ⟨b,D,hb,hD,hfuture⟩:=source_future_plant_kernel_information_event (μ:=μ)
    p q m e truth hmin Γ hΓ v s K η hv hs hs4 hK hη
  obtain ⟨δ,c,C,hδ,hc,hC,hpath⟩:=source_transition_path_sandwich p q m e truth hB Γ a b A Y D ha hb hA hD.le
  refine ⟨δ,c,C,D,hδ,hc,hC,hD,?_⟩
  intro F w hw hvar hmean hhigh N
  let H:=shiftedFiltration F N
  let wf:=fun j : ℕ=>w (N+j)
  have hwf (n : ℕ) : Measurable[H (n+1)] (wf n):=by
    simpa only [H,wf,shiftedFiltration,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hw (N+n)
  have hvf (n : ℕ) : μ[(fun ω=>wf n ω^2)|H n]=ᵐ[μ]fun _=>v:=by
    simpa only [H,wf,shiftedFiltration,Nat.add_comm] using hvar (N+n)
  have hmf (n : ℕ) : μ[wf n|H n]=ᵐ[μ]fun _=>0:=by
    simpa only [H,wf,shiftedFiltration,Nat.add_comm] using hmean (N+n)
  have hhf (n : ℕ) : positiveConditionalMoment (H n) μ (fun ω=>ENNReal.ofReal (|wf n ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K:=by
    simpa only [H,wf,shiftedFiltration,Nat.add_comm] using hhigh (N+n)
  obtain ⟨E,hE,hEP,hEB⟩:=hfuture H wf hwf hvf hmf hhf 0
  refine ⟨E,hE,?_,?_⟩
  · simpa only [H,shiftedFiltration,Nat.zero_add] using hEP
  · intro ω hω θ s₀ r M₀ T L J Λ hL hJ hΛ hRJ hDL hphysical hχ hgain hclose href hM
    apply hpath θ s₀ r (fun j=>w (N+j) ω) M₀ T L J Λ 1 D hL hJ hΛ
      zero_le_one hRJ hD.le hDL hphysical hχ hgain hclose href
    · intro t ht
      simpa only [Nat.zero_add,wf] using (hEB ω hω t).1
    · exact hM
    · intro t ht x
      have hx : P*ᵥ(x-P*ᵥx)=0 := by rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hP.2,sub_self]
      have hh:=(hEB ω hω t).2
        (varyingOutputSignal p q truth θ s₀ r (fun j=>w (N+j) ω))
        (varyingInputSignal p q truth θ s₀ r (fun j=>w (N+j) ω))
        (varying_signal_plant_equation p q truth θ s₀ r (fun j=>w (N+j) ω)) (x-P*ᵥx) hx
      simpa only [Nat.zero_add,varying_regressor_signal_coordinates,wf] using hh

end GramCov.FrozenTracking
