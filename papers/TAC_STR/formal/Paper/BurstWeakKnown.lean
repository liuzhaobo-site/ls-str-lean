import Paper.BurstBoundaryEndpoint
import Paper.SourceFilterGram
import Paper.SourceAnnihilatorCE
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Matrix Polynomial PowerSeries MeasureTheory Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow

-- latex/main.tex:1041. This is the actual CE identity, with the same signal and parameter estimate.
theorem source_actual_weak_error_equation (p q : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ)
    (hg : Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w n)≠0) :
    polynomialFilter D (polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) (n:ℤ)=r n+
      Paper002.closedTrajectory p q truth s₀ r w n ⬝ᵥ(truth-(Paper002.closedRun p q truth s₀ r w n).1.1) := by
  have hA : D*Ac= -impulseOutputPolynomial p q truth:=by linear_combination -hmodelA
  have hp:=actual_projection_filter_pairing p q truth truth s₀ r w n
  have hc:=Paper002.closed_ce p q (Paper002.closedRun p q truth s₀ r w n) (r n) hg
  change Paper002.closedTrajectory p q truth s₀ r w n ⬝ᵥ(Paper002.closedRun p q truth s₀ r w n).1.1=r n at hc
  rw [map_sub,Pi.sub_apply,←polynomial_filter_composition,←polynomial_filter_composition,←hmodelB,hA,map_neg]
  simp only [Pi.add_apply,LinearMap.neg_apply,Pi.neg_apply] at hp ⊢
  rw [dotProduct_sub]
  linarith

noncomputable def initialKnownWeakSignal (D : ℝ[X]) (c : ℕ → ℝ) (q r : ℤ → ℝ) : ℤ → ℝ:=
  fun t=>if 0≤t then PowerSeries.coeff t.toNat (PowerSeries.mk c*
    (PowerSeries.mk (fun j : ℕ=>r (j:ℤ))-(initialHistoryPolynomial D q:PowerSeries ℝ))) else q t

noncomputable def residualWeakSignal (c : ℕ → ℝ) (ε : ℤ → ℝ) : ℤ → ℝ:=futureFilterResponse c ε

-- The recorded negative q history is retained in the initially known part, not reset.
theorem actual_weak_known_decomposition (D : ℝ[X]) (c : ℕ → ℝ) (q r ε : ℤ → ℝ)
    (hinv : (D:PowerSeries ℝ)*PowerSeries.mk c=1)
    (heq : ∀n : ℕ,polynomialFilter D q (n:ℤ)=r (n:ℤ)+ε (n:ℤ)) :
    q=initialKnownWeakSignal D c q r+residualWeakSignal c ε := by
  have hsol:=actual_causal_inverse_with_history D c q (r+ε) hinv heq
  have hsum : PowerSeries.mk (fun n : ℕ=>(r+ε) (n:ℤ))=
      PowerSeries.mk (fun n : ℕ=>r (n:ℤ))+PowerSeries.mk (fun n : ℕ=>ε (n:ℤ)):=by
    ext n;simp only [PowerSeries.coeff_mk,map_add,Pi.add_apply]
  rw [hsum] at hsol
  ext t
  by_cases ht : 0≤t
  · obtain ⟨n,rfl⟩:=Int.eq_ofNat_of_zero_le ht
    have hh:=congrArg (PowerSeries.coeff n) hsol
    simp only [PowerSeries.coeff_mk] at hh
    simp only [Pi.add_apply,initialKnownWeakSignal,residualWeakSignal,futureFilterResponse,
      Int.natCast_nonneg,if_true,Int.toNat_natCast]
    rw [hh]
    simp only [mul_add,mul_sub,map_add,map_sub]
    ring
  · simp only [Pi.add_apply,initialKnownWeakSignal,residualWeakSignal,futureFilterResponse,
      if_neg ht,add_zero]

theorem initial_history_coefficient_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (D : ℝ[X]) (q : ℤ → Ω → ℝ) (hq : ∀t<0,Measurable (q t)) (n : ℕ) :
    Measurable (fun ω=>(initialHistoryPolynomial D (fun t=>q t ω)).coeff n) := by
  simp only [initial_history_polynomial_coefficient,polynomial_filter_coefficients]
  apply Finset.measurable_sum
  intro j hj
  apply measurable_const.mul
  dsimp only [negativeHistory]
  by_cases ht : (n:ℤ)-(j:ℤ)<0
  · simp only [if_pos ht]
    exact hq _ ht
  · simp only [if_neg ht]
    exact measurable_const

theorem initial_known_weak_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (D : ℝ[X]) (c : ℕ → ℝ) (q r : ℤ → Ω → ℝ)
    (hq : ∀t<0,Measurable (q t)) (hr : ∀t,Measurable (r t)) (t : ℤ) :
    Measurable (fun ω=>initialKnownWeakSignal D c (fun j=>q j ω) (fun j=>r j ω) t) := by
  unfold initialKnownWeakSignal
  by_cases ht : 0≤t
  · simp only [if_pos ht,PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,PowerSeries.coeff_mk,map_sub,Polynomial.coeff_coe]
    apply Finset.measurable_sum
    intro j hj
    exact measurable_const.mul ((hr _).sub (initial_history_coefficient_measurable D q hq _))
  · simp only [if_neg ht]
    exact hq t (by omega)

end GramCov.RecordMeasure
