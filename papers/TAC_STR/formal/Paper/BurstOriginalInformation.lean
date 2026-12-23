import Paper.BurstOriginalLagProbability
import Paper.BurstPlantOccupation
import Paper.BurstSignalInformation
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory ENNReal BigOperators Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure FirStoppedScore GuoGlobal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- latex/main.tex:1004-1011, original (C.3), with the original random ν-moment envelope and arbitrary true auxiliary feedback.
-- Fix a localization constant first. The all-N conditional lower bound is then eventual at almost every original sample point.
theorem source_original_future_information_event (p q m : ℕ) (e : Fin m ≃ Fin (p+(q+1)))
    (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (hΓ : Function.Injective (fun x : Vec m=>Γ*ᵥx))
    (σ ν η : ℝ) (hσ : 0<σ^2) (hν : 2<ν) (hη : 0<η)
    (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hvar : ∀ n,μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>σ^2)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ]fun _=>0)
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x=>ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K) :
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∀ᵐ ω ∂μ,∃ R c C : ℝ,0<R ∧ 0<c ∧ 0<C ∧
      let E:=fun N=>futureNoiseLagGood w N (q+1) (σ^2) (σ^2/(2*((q+1:ℕ):ℝ))) R
      (∀ N,MeasurableSet (E N) ∧ ∀ ξ∈E N,∀ t : ℕ,
        (∑ n∈Finset.range t,w (N+n) ξ^2)≤C*((t:ℝ)+1) ∧
        ∀ (Y U : ℤ → ℝ),
          (∀ n : ℕ,polynomialFilter (1-impulseOutputPolynomial p q truth) Y (n:ℤ)=
            polynomialFilter (impulseInputPolynomial p q truth) U (n:ℤ)+w (N+n) ξ) →
          ∀ (A₀ : Mat (p+(q+1))) (x : Vec m),
            (c*(t:ℝ)-C)*(x ⬝ᵥ((1-P)*ᵥx))≤
              x ⬝ᵥ(((1-P)*(Γᵀ*(information A₀ (physicalSignalRegressor p q Y U) t-A₀)*Γ)*(1-P))*ᵥx)) ∧
      ∀ᶠ N in atTop,1-η≤(μ[(E N).indicator (fun _=>(1:ℝ))|F N]) ω := by
  dsimp only
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  have hP:=pulled_projection_properties e (rangeProjection G hG)
    (range_projection_symmetric G hG) (range_projection_idempotent G hG)
  let ε:=σ^2/(2*((q+1:ℕ):ℝ))
  have hε : 0<ε := by dsimp [ε];positivity
  obtain ⟨s,hs,hsν,hs3,hlag⟩:=original_future_noise_lag_probability (μ:=μ) (q+1) (by omega)
    σ ν ε (η/2) hσ hν hε (by positivity) F w hw hvar hmean hhigh
  filter_upwards [hlag] with ω hω
  obtain ⟨m₀,R,hR,hm₀,hEm,hprob⟩:=hω
  obtain ⟨c,C₀,hc,hC₀,hinfo⟩:=plant_kernel_occupation_from_lag_bounds p q m e truth
    (minimum_phase_input_nonzero p q truth hmin) Γ hΓ (σ^2) R hσ hR.le
  let C:=C₀+σ^2+ε+R+1
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨R,c,C,hR,hc,hC,?_,?_⟩
  · intro N
    refine ⟨hEm N,?_⟩
    intro ξ hξ t
    have hlagξ:=hξ
    change ∀ u : ℕ,(∑ n∈Finset.range u,w (N+n) ξ^2)≤(σ^2+ε)*(u:ℝ)+R ∧
      ∀ i j : Fin (q+1),|((∑ n∈Finset.range u,w (N+n+i.val) ξ*w (N+n+j.val) ξ)-
        (if i=j then σ^2*(u:ℝ) else 0))|≤ε*(u:ℝ)+R at hlagξ
    constructor
    · have hh:=(hlagξ t).1
      dsimp [C]
      nlinarith [mul_nonneg hC₀.le (Nat.cast_nonneg (α:=ℝ) t),mul_nonneg hR.le (Nat.cast_nonneg (α:=ℝ) t)]
    · intro Y U hplant A₀ x
      apply projected_information_lower P
        (Γᵀ*(information A₀ (physicalSignalRegressor p q Y U) t-A₀)*Γ)
        hP.1 hP.2 (c*(t:ℝ)-C) _ x
      intro z hz
      have hlags (u : ℕ) (i j : Fin (q+1)) :
          |((∑ n∈Finset.range u,w (N+(n+i.val)) ξ*w (N+(n+j.val)) ξ)-
            (if i=j then σ^2*(u:ℝ) else 0))|≤ε*(u:ℝ)+R := by
        simpa only [Nat.add_assoc] using (hlagξ u).2 i j
      have hh:=hinfo Y U (fun j=>w (N+j) ξ) hplant 0 (by simpa only [Nat.zero_add,ε] using hlags) t z hz
      have hquad : z ⬝ᵥ((Γᵀ*(information A₀ (physicalSignalRegressor p q Y U) t-A₀)*Γ)*ᵥz)=
          ∑ n∈Finset.range t,((Γᵀ*ᵥphysicalSignalRegressor p q Y U n) ⬝ᵥz)^2 := by
        have he:=signal_information_window_quadratic (physicalSignalRegressor p q Y U) Γ A₀ 0 t z
        simpa only [Nat.zero_add,information,Finset.sum_range_zero,add_zero] using he
      rw [hquad]
      have hcoeff : c*(t:ℝ)-C≤c*(t:ℝ)-C₀ := by dsimp [C];linarith
      exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)).trans (by simpa only [Nat.zero_add] using hh)
  · simpa only [show 1-2*(η/2)=1-η by ring] using hprob

end Paper002.Moment.BurstWindow
