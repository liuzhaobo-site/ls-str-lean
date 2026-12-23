import TAC.HistoryDirection
import Paper.FrozenSignal
namespace TAC
open Paper002 Paper002.Moment.BurstWindow Matrix GramCov.SourceWeak GramCov.FrozenTracking
set_option maxHeartbeats 1800000
-- main.tex 288–300. Cancellation of equal prehistories before passing to series.
theorem difference_series (p q : ℕ) (θ : Vec (p+(q+1))) (s u : ClosedState p q)
    (hs : s.2 = u.2) (r w : ℕ → ℝ) :
    let Y := observedOutputSignal p q θ s r w - observedOutputSignal p q θ u r 0
    let U := observedInputSignal p q θ s r w - observedInputSignal p q θ u r 0
    let y := PowerSeries.mk (fun j : ℕ => Y j)
    let b := PowerSeries.mk (fun j : ℕ => U j)
    let A := 1-impulseOutputPolynomial p q θ
    let B := impulseInputPolynomial p q θ
    (A : PowerSeries ℝ)*y = (B : PowerSeries ℝ)*b + PowerSeries.mk w ∧
    ∀ v, PowerSeries.mk (fun j => (closedTrajectory p q θ s r w j -
      closedTrajectory p q θ u r 0 j) ⬝ᵥ v) =
      (impulseOutputPolynomial p q v : PowerSeries ℝ)*y +
      (impulseInputPolynomial p q v : PowerSeries ℝ)*b := by
  intro Y U y b A B
  have hy : ∀ j < 0, Y j = 0 := by
    intro j hj
    cases j with
    | ofNat n => exact (not_lt.mpr (Int.natCast_nonneg n) hj).elim
    | negSucc => simp [Y,observedOutputSignal,actualOutputSignal,hs]
  have hu : ∀ j < 0, U j = 0 := by
    intro j hj
    cases j with
    | ofNat n => exact (not_lt.mpr (Int.natCast_nonneg n) hj).elim
    | negSucc => simp [U,observedInputSignal,actualInputSignal,hs]
  constructor
  · ext n
    rw [map_add,PowerSeries.coeff_mk,← zero_prehistory_filter_series A Y hy,
      ← zero_prehistory_filter_series B U hu]
    simp only [Y,U,map_sub,Pi.sub_apply]
    simp only [A,B,actual_observed_plant_equation,Pi.zero_apply]
    ring
  · intro v
    ext n
    rw [PowerSeries.coeff_mk,map_add,← zero_prehistory_filter_series _ Y hy,
      ← zero_prehistory_filter_series _ U hu,sub_dotProduct]
    rw [← actual_observed_signal_regressor p q θ s r w,← actual_observed_signal_regressor p q θ u r 0,
      plant_regressor_filter_pairing,plant_regressor_filter_pairing]
    simp only [Y,U,map_sub,Pi.sub_apply,Pi.add_apply]
    ring

-- main.tex 288–300. Exact transfer equation, valid even at the first sample.
theorem arx_transfer (p q : ℕ) (θ v : Vec (p+(q+1))) (s : ClosedState p q)
    (hg : θ (Fin.natAdd p 0) ≠ 0) (r w : ℕ → ℝ) :
    let u : ClosedState p q := ((θ,s.1.2),s.2)
    let A := 1-impulseOutputPolynomial p q θ
    let B := impulseInputPolynomial p q θ
    let J := impulseInputPolynomial p q v
    let T := A*J + B*impulseOutputPolynomial p q v
    let D := PowerSeries.mk (fun j => (closedTrajectory p q θ s r w j -
      closedTrajectory p q θ u r 0 j) ⬝ᵥ v)
    (B : PowerSeries ℝ)*D = (T : PowerSeries ℝ)*PowerSeries.mk (closedResidual p q θ s r w)
      + ((T-J : Polynomial ℝ) : PowerSeries ℝ)*PowerSeries.mk w := by
  intro u A B J T D
  have hi (j) : (closedRun p q θ u r 0 j).1.1 = θ := by
    induction j with
    | zero => rfl
    | succ j ih => simp [closedRun,closedStep,update,ih]
  have hid (j) : closedTrajectory p q θ u r 0 j ⬝ᵥ θ = r j := by
    have h := closed_ce p q (closedRun p q θ u r 0 j) (r j) (by rwa [closedGain,hi])
    rw [hi] at h
    exact h
  let Y := observedOutputSignal p q θ s r w - observedOutputSignal p q θ u r 0
  let y := PowerSeries.mk (fun j : ℕ => Y j)
  have hy : y = PowerSeries.mk (closedResidual p q θ s r w) + PowerSeries.mk w := by
    ext n
    simp only [y,PowerSeries.coeff_mk,map_add,Y,Pi.sub_apply,observedOutputSignal,
      if_pos (show -(p:ℤ) ≤ (n:ℤ) by omega),closedResidual]
    change closedTrajectory p q θ s r w n ⬝ᵥ θ + w n - (closedTrajectory p q θ u r 0 n ⬝ᵥ θ + 0) = _
    rw [hid]
    ring
  obtain ⟨h1,h2⟩ := difference_series p q θ s u rfl r w
  unfold D
  rw [h2 v]
  change (A : PowerSeries ℝ)*y = _ at h1
  rw [hy] at h1
  unfold T
  simp only [Polynomial.coe_sub,Polynomial.coe_add,Polynomial.coe_mul]
  rw [show PowerSeries.mk (fun j : ℕ => (observedOutputSignal p q θ s r w - observedOutputSignal p q θ u r 0) j) = _ from hy]
  unfold J B A at *
  linear_combination -(J : PowerSeries ℝ) * h1

-- main.tex 288–300. Split the causal filter into residual and noise parts.
theorem arx_split (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hg : θ (Fin.natAdd p 0) ≠ 0) (r w : ℕ → ℝ)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0) :
    ∃ c : ℕ → ℝ, Summable (fun n => |c n|) ∧ ∀ v : Vec (p+(q+1)),
    let u : ClosedState p q := ((θ,s.1.2),s.2)
    let A := 1-impulseOutputPolynomial p q θ
    let B := impulseInputPolynomial p q θ
    let J := impulseInputPolynomial p q v
    let T := A*J + B*impulseOutputPolynomial p q v
    let D := PowerSeries.mk (fun j => (closedTrajectory p q θ s r w j -
      closedTrajectory p q θ u r 0 j) ⬝ᵥ v)
    D = PowerSeries.mk c * (T : PowerSeries ℝ)*PowerSeries.mk (closedResidual p q θ s r w)
      + PowerSeries.mk c * ((T-J : Polynomial ℝ) : PowerSeries ℝ)*PowerSeries.mk w := by
  obtain ⟨c,_,hc,_,hi⟩ := minimum_phase_causal_inverse _ hB
  refine ⟨c,hc,?_⟩
  intro v u A B J T D
  rw [mul_assoc (PowerSeries.mk c),mul_assoc (PowerSeries.mk c),← mul_add,
    ← arx_transfer p q θ v s hg r w,← mul_assoc,mul_comm (PowerSeries.mk c),hi,one_mul]
end TAC
