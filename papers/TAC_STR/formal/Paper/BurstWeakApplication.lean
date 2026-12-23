import Paper.BurstWeakKnown
import Paper.SourceAnnihilatorRepresentation
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Polynomial PowerSeries MeasureTheory Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow

-- This actual residual is defined at every time, even beyond the controlled prefix.
noncomputable def actualWeakResidual (D : ℝ[X]) (q : ℤ → ℝ) (r : ℕ → ℝ) : ℤ → ℝ:=
  polynomialFilter D q-natInnovationSignal r

theorem actual_weak_residual_equation (D : ℝ[X]) (q : ℤ → ℝ) (r : ℕ → ℝ) (n : ℕ) :
    polynomialFilter D q (n:ℤ)=natInnovationSignal r (n:ℤ)+actualWeakResidual D q r (n:ℤ) := by
  simp only [actualWeakResidual,Pi.sub_apply]
  ring

theorem source_actual_weak_split (p q : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc : ℝ[X]) (c : ℕ → ℝ) (hinv : (D:PowerSeries ℝ)*PowerSeries.mk c=1)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) :
    let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
    qsig=initialKnownWeakSignal D c qsig (natInnovationSignal r)+
      residualWeakSignal c (actualWeakResidual D qsig r) := by
  dsimp only
  exact actual_weak_known_decomposition D c _ (natInnovationSignal r) _ hinv
    (actual_weak_residual_equation D _ r)

theorem source_actual_weak_residual_identity (p q : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ)
    (hg : Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w n)≠0) :
    actualWeakResidual D (polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) r (n:ℤ)=
      Paper002.closedTrajectory p q truth s₀ r w n ⬝ᵥ(truth-(Paper002.closedRun p q truth s₀ r w n).1.1) := by
  simp only [actualWeakResidual,Pi.sub_apply,nat_innovation_signal_ofNat]
  rw [source_actual_weak_error_equation p q truth D Ac Bc hmodelA hmodelB s₀ r w n hg]
  ring

theorem source_actual_weak_residual_energy (p q : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (T : ℕ) (δ : ℝ) (hδ : 0≤δ)
    (hgain : ∀n<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w n)≠0)
    (hclose : ∀n<T,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w n).1.1-truth)‖≤δ) :
    (∑n∈Finset.range T,(actualWeakResidual D
      (polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
        polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) r (n:ℤ))^2)≤
      δ^2*(∑n∈Finset.range T,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀ r w n)‖^2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hnT:=Finset.mem_range.mp hn
  rw [source_actual_weak_residual_identity p q truth D Ac Bc hmodelA hmodelB s₀ r w n (hgain n hnT)]
  have hcs:=GramCov.dot_square_le_energy (Paper002.closedTrajectory p q truth s₀ r w n)
    (truth-(Paper002.closedRun p q truth s₀ r w n).1.1)
  have hnorm (x : Vec (p+(q+1))) : (∑i,x i^2)=‖WithLp.toLp 2 x‖^2:=by
    simp only [EuclideanSpace.norm_sq_eq,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
  rw [hnorm,hnorm] at hcs
  have herr : ‖WithLp.toLp 2 (truth-(Paper002.closedRun p q truth s₀ r w n).1.1)‖≤δ:=by
    simpa only [WithLp.toLp_sub,norm_sub_rev] using hclose n hnT
  have hh:=pow_le_pow_left₀ (norm_nonneg _) herr 2
  exact hcs.trans (by nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀ r w n)‖)])

end GramCov.RecordMeasure
