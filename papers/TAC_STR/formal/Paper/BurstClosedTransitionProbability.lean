import Paper.BurstClosedTransition
import Paper.BurstCanonicalLS
import Paper.ConditionalNoiseEvents
import Paper.BurstPlantFutureProbability
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal MatrixOrder
namespace GramCov.FrozenTracking
open GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.GrowthState Paper002.Moment.BurstWindow
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- latex/main.tex:995-1038. The original C.3 and actual A.3 events are intersected before the actual CE nonexit argument.
-- Deterministic K is only the localized noise premise; the original random envelope is handled by actual coupling separately.
theorem source_closed_transition_probability (p q m k : ℕ)
    (e : Fin (m+(k+1)) ≃ Fin (p+(q+1))) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (a A Y v s K η : ℝ) (ha : 0<a) (hA : 0≤A)
    (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hη : 0<η) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat (m+(k+1)):=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∃ δ c C B D R : ℝ,0<δ ∧ 0<c ∧ 0<C ∧ 0<B ∧ 0<D ∧ 1≤R ∧
      ∀ (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (r w : ℕ → Ω → ℝ),
      (∀ ω,(s₀ ω).1.2.PosDef) → Measurable[F 0] s₀ →
      (∀ n,Measurable[F 0] (r n)) → (∀ n,Measurable[F (n+1)] (w n)) →
      (∀ n,μ[w n|F n]=ᵐ[μ]fun _=>0) →
      (∀ n,μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>v) →
      (∀ n,positiveConditionalMoment (F n) μ (fun ω=>ENNReal.ofReal (|w n ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K) →
      ∃ E : Set Ω,MeasurableSet E ∧
        ((fun _=>1-2*η)≤ᵐ[μ]μ[E.indicator (fun _=>(1:ℝ))|F 0]) ∧
        ∀ ω∈E,∀ (T : ℕ) (κ Λ L J : ℝ),
        0≤κ → 1≤Λ → 1≤L → 0≤J → R≤J*Λ → D≤a*L/2 → (T:ℝ)≤J*Λ →
        GuoBursts.physicalHistorySquare p q (s₀ ω)≤A*J*Λ →
        let run:=Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω)
        let θ:=fun j=>(run j).1.1
        let M₀:=Γᵀ*(s₀ ω).1.2*Γ
        let M:=fun j=>Γᵀ*(run j).1.2*Γ
        let ec:=fun j=>coordinateVector (canonicalError p q m k truth (run j).1.1 Ac Bc S W hbij)
        ‖WithLp.toLp 2 (plantKernelBoundaryState p q (m+(k+1)) truth (Γ*(1-P))
          (varyingOutputSignal p q truth θ (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))
          (varyingInputSignal p q truth θ (s₀ ω) (fun j=>r j ω) (fun j=>w j ω)) (fun j=>w j ω) 0)‖^2≤A*L →
        (∀ j<T,|r j ω|≤Y) →
        (∀ x : Vec (m+(k+1)),a*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2 (P*ᵥx)‖^2)≤x ⬝ᵥ(M₀*ᵥx)) →
        ec 0 ⬝ᵥ(M₀*ᵥec 0)≤A*κ → B*(κ+R+Λ)/L<δ^2 →
        ∀ t≤T,‖WithLp.toLp 2 (ec t)‖<δ ∧
          ‖WithLp.toLp 2 (ec t)‖^2≤B*(κ+R+Λ)/L ∧
          ∀ x : Vec (m+(k+1)),
            c*(L+(t:ℝ)/Λ)*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M t*ᵥx) ∧
            x ⬝ᵥ(M t*ᵥx)≤(1+C*Λ)*(x ⬝ᵥ(M₀*ᵥx))+C*((t:ℝ)+R)*‖WithLp.toLp 2 x‖^2 := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P : Mat (m+(k+1)):=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  have hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0:=by
    intro z hz
    simpa only [Polynomial.eval_map,Polynomial.aeval_def,trueInputCoefficients,input_polynomial_ofFn] using hB z hz
  obtain ⟨b,D,hb,hD,hfuture⟩:=source_future_plant_kernel_information_event (μ:=μ)
    p q (m+(k+1)) e truth hmin Γ (source_coordinate_bijective p q m k Ac Bc S W hbij).1 v s K η hv hs hs4 hK hη
  obtain ⟨δ,c,C,B,hδ,hc,hC,hBpos,hpath⟩:=source_closed_transition_prefix p q m k e truth hB Ac Bc S W hbij
    a b A Y D (2*(v+1)) ha hb hA hD.le (by positivity)
  obtain ⟨Rls,hRls,hls⟩:=source_transition_canonical_ls_event (μ:=μ) p q m k e truth Ac Bc S W hbij
    v s K η hv hs hs4 hη
  let R:=1+Rls
  have hR : 1≤R:=by dsimp [R];linarith
  refine ⟨δ,c,C,B,D,R,hδ,hc,hC,hBpos,hD,hR,?_⟩
  intro F s₀ r w hI hs₀ hr hw hmean hvar hhigh
  obtain ⟨E,hE,hEP,hEB⟩:=hfuture F w hw hvar hmean hhigh 0
  obtain ⟨H,hH,hHP,hHB⟩:=hls F s₀ r w hI hs₀ hr hw hmean hvar hhigh
  refine ⟨E∩H,hE.inter hH,?_,?_⟩
  · have hp:=conditional_intersection_variable_lower μ (F 0) (F.le 0) E H hE hH (fun _=>η) (fun _=>η) hEP hHP
    simpa only [two_mul] using hp
  · intro ω hω T κ Λ L J hκ hΛ hL hJ hRJ hDL hTJ hphysical
    intro hχ href hprior hV hsmall
    apply hpath (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) T κ R Λ L J D
      (hI ω) hκ (zero_le_one.trans hR) hΛ hL hJ hRJ hD.le hDL hTJ hphysical hχ href
    · intro t ht
      have hh:=(hEB ω hω.1 t).1
      simp only [Nat.zero_add] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (by linarith : (t:ℝ)+1≤(t:ℝ)+R) hD.le)
    · exact hprior
    · intro t ht x
      have hP:=(pulled_projection_properties e (rangeProjection G hG)
        (range_projection_symmetric G hG) (range_projection_idempotent G hG))
      have hx : P*ᵥ(x-P*ᵥx)=0:=by rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hP.2,sub_self]
      have hh:=(hEB ω hω.1 t).2
        (varyingOutputSignal p q truth (fun j=>(Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) j).1.1)
          (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))
        (varyingInputSignal p q truth (fun j=>(Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) j).1.1)
          (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))
        (varying_signal_plant_equation p q truth _ (s₀ ω) (fun j=>r j ω) (fun j=>w j ω)) (x-P*ᵥx) hx
      simpa only [Nat.zero_add,varying_regressor_signal_coordinates,actual_closed_varying_regressor] using hh
    · intro t ht hg
      have hh:=hHB ω hω.2 t hg
      simp only [Paper002.closedRun] at hh hV
      have hRlsR : Rls≤R:=by dsimp [R];linarith
      exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hV,hRlsR]) (by positivity))
    · exact hsmall

end GramCov.FrozenTracking
