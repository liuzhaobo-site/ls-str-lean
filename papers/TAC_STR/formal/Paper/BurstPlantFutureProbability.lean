import Paper.BurstPlantOccupation
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure FirStoppedScore GuoGlobal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- latex/main.tex:1006-1011, C.3: the same future event holds for all times and all actual controller/reference paths.
-- The deterministic uniform s-moment bound is the original localized/replaced-noise premise, explicitly retained here.
theorem source_future_plant_kernel_information_event (p q m : ℕ) (e : Fin m ≃ Fin (p+(q+1)))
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
            ∀ x : Vec m,P*ᵥx=0 →
            (c*(t:ℝ)-C)*‖WithLp.toLp 2 x‖^2≤
              ∑ n∈Finset.range t,((Γᵀ*ᵥphysicalSignalRegressor p q Y U (N+n)) ⬝ᵥx)^2 := by
  dsimp only
  let δ:=v/(2*((q+1:ℕ):ℝ))
  have hδ : 0<δ:=by dsimp only [δ];positivity
  obtain ⟨R,hR,hnoise⟩:=uniform_future_noise_lag_event (μ:=μ) (q+1) (by omega) v s K δ η hv hs hs4 hK hδ hη
  obtain ⟨c,C,hc,hC,hinfo⟩:=plant_kernel_occupation_from_lag_bounds p q m e truth
    (minimum_phase_input_nonzero p q truth hmin) Γ hΓ v R hv hR.le
  let Ctotal:=C+(v+δ+R+1)
  have hCT : 0<Ctotal:=by dsimp only [Ctotal];positivity
  refine ⟨c,Ctotal,hc,hCT,?_⟩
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
  obtain ⟨E,hE,hEP,hEB⟩:=hnoise H wf hwf hvf hmf hhf
  refine ⟨E,hE,?_,?_⟩
  · simpa only [H,shiftedFiltration,Nat.zero_add] using hEP
  · intro ω hω t
    have hb:=hEB ω hω t
    constructor
    · have hh:=hb.1
      change (∑ n∈Finset.range t,w (N+n) ω^2)≤(v+δ)*(t:ℝ)+R at hh
      dsimp only [Ctotal]
      nlinarith only [hh,mul_nonneg hC.le (Nat.cast_nonneg (α:=ℝ) t),mul_nonneg hR.le (Nat.cast_nonneg (α:=ℝ) t),hC,hv,hδ,hR,Nat.cast_nonneg (α:=ℝ) t]
    · intro Y U hplant x hx
      have he (u : ℕ) := (hEB ω hω u).2
      have hh:=hinfo Y U (fun j=>w j ω) hplant N he t x hx
      have hcoeff : c*(t:ℝ)-Ctotal≤c*(t:ℝ)-C:=by dsimp only [Ctotal];linarith
      exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)).trans hh
end Paper002.Moment.BurstWindow
