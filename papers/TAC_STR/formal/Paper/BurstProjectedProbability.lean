import Paper.BurstPlantFutureProbability
import Paper.BurstSignalInformation
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure FirStoppedScore GuoGlobal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- latex/main.tex:1006-1011, exact same PiK projected LS information increment, with arbitrary actual controller.
theorem source_future_projected_information_event (p q m : ℕ) (e : Fin m ≃ Fin (p+(q+1)))
    (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (hΓ : Function.Injective (fun x : Vec m=>Γ*ᵥx))
    (v s K η : ℝ) (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hη : 0<η) :
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ),
      (∀ n,Measurable[F (n+1)] (w n)) →
      (∀ n,μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>v) →
      (∀ n,μ[w n|F n]=ᵐ[μ]fun _=>0) →
      (∀ n,positiveConditionalMoment (F n) μ (fun ω=>ENNReal.ofReal (|w n ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K) →
      ∀ N : ℕ,∃ E : Set Ω,MeasurableSet E ∧
        ((fun _=>1-η)≤ᵐ[μ]μ[E.indicator (fun _=>(1:ℝ))|F N]) ∧
        ∀ ω∈E,∀ t : ℕ,(∑ n∈Finset.range t,w (N+n) ω^2)≤C*((t:ℝ)+1) ∧
          ∀ (Y U : ℤ → ℝ),
            (∀ n : ℕ,polynomialFilter (1-impulseOutputPolynomial p q truth) Y (n:ℤ)=
              polynomialFilter (impulseInputPolynomial p q truth) U (n:ℤ)+w n ω) →
            ∀ (A₀ : Mat (p+(q+1))) (x : Vec m),
              (c*(t:ℝ)-C)*(x ⬝ᵥ((1-P)*ᵥx))≤
                x ⬝ᵥ(((1-P)*(Γᵀ*(information A₀ (physicalSignalRegressor p q Y U) (N+t)-
                  information A₀ (physicalSignalRegressor p q Y U) N)*Γ)*(1-P))*ᵥx) := by
  dsimp only
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P:Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  have hp:=pulled_projection_properties e (rangeProjection G hG)
    (range_projection_symmetric G hG) (range_projection_idempotent G hG)
  obtain ⟨c,C,hc,hC,hb⟩:=source_future_plant_kernel_information_event (μ:=μ) p q m e truth hmin Γ hΓ v s K η hv hs hs4 hK hη
  refine ⟨c,C,hc,hC,?_⟩
  intro F w hw hvar hmean hhigh N
  obtain ⟨E,hE,hEP,hEB⟩:=hb F w hw hvar hmean hhigh N
  refine ⟨E,hE,hEP,?_⟩
  intro ω hω t
  have hh:=hEB ω hω t
  refine ⟨hh.1,?_⟩
  intro Y U hplant A₀ x
  apply projected_information_lower P
    (Γᵀ*(information A₀ (physicalSignalRegressor p q Y U) (N+t)-information A₀ (physicalSignalRegressor p q Y U) N)*Γ)
    hp.1 hp.2 (c*(t:ℝ)-C) _ x
  intro z hz
  rw [signal_information_window_quadratic]
  exact hh.2 Y U hplant z hz

end Paper002.Moment.BurstWindow
