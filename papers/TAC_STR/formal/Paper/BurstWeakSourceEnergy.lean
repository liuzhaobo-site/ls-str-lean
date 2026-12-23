import Paper.BurstWeakLagBounds
import Paper.BurstWeakApplication
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Polynomial PowerSeries MeasureTheory Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow

-- latex/main.tex:1041-1048. The actual source constructs its own stable D inverse before all data.
theorem source_actual_weak_energy_decomposition (p q k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hD : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z D≠0) (hdk : D.natDegree≤k) :
    ∃(c : ℕ → ℝ) (C : ℝ),1≤C ∧ Summable (fun n=>|c n|) ∧
      (D:PowerSeries ℝ)*PowerSeries.mk c=1 ∧
      ∀(s₀ : ClosedState p q) (r w : ℕ → ℝ),
      let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
        polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
      let qd:=initialKnownWeakSignal D c qsig (natInnovationSignal r)
      let qe:=residualWeakSignal c (actualWeakResidual D qsig r)
      (∀t : ℤ,qsig t=qd t+qe t) ∧
      (∀t<0,qd t=qsig t ∧ qe t=0) ∧
      ∀(T : ℕ) (δ : ℝ),0≤δ →
      (∀n<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w n)≠0) →
      (∀n<T,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w n).1.1-truth)‖≤δ) →
      (∑t∈Finset.range T,‖WithLp.toLp 2 (fun i : Fin (k+1)=>qd ((t:ℤ)-(i:ℤ)))‖^2)≤
        C*(‖WithLp.toLp 2 (weakEndState qsig 0 k)‖^2+∑t∈Finset.range T,(r t)^2) ∧
      (∑t∈Finset.range T,‖WithLp.toLp 2 (fun i : Fin (k+1)=>qe ((t:ℤ)-(i:ℤ)))‖^2)≤
        C*δ^2*(∑t∈Finset.range T,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀ r w t)‖^2) := by
  obtain ⟨c,hc0,hc,hgeom,hinv⟩:=minimum_phase_causal_inverse D hD
  obtain ⟨Cd,hCd,hknown⟩:=initially_known_weak_lag_energy D c hc k hdk
  let Ce:=(k+1:ℕ)*(∑'n,|c n|)^2
  let C:=max 1 (max Cd Ce)
  have hC : 1≤C:=le_max_left _ _
  have hCdC : Cd≤C:=(le_max_left _ _).trans (le_max_right _ _)
  have hCeC : Ce≤C:=(le_max_right _ _).trans (le_max_right _ _)
  have hCe : 0≤Ce:=by dsimp [Ce];positivity
  refine ⟨c,C,hC,hc,hinv,?_⟩
  intro s₀ r w
  dsimp only
  let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
    polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
  have hsplit:=source_actual_weak_split p q truth D Ac Bc c hinv s₀ r w
  refine ⟨fun t=>congrFun hsplit t,fun t ht=>⟨initial_known_weak_negative_history D c qsig _ t ht,
    residual_weak_negative_history c _ t ht⟩,?_⟩
  intro T δ hδ hgain hclose
  have hd:=hknown qsig (natInnovationSignal r) T
  simp only [nat_innovation_signal_ofNat] at hd
  have hnon : 0≤‖WithLp.toLp 2 (weakEndState qsig 0 k)‖^2+∑t∈Finset.range T,(r t)^2:=by positivity
  have he:=residual_weak_lag_energy c hc (actualWeakResidual D qsig r) k T
  have hr:=source_actual_weak_residual_energy p q truth D Ac Bc hmodelA hmodelB s₀ r w T δ hδ hgain hclose
  have hm:=mul_le_mul_of_nonneg_left hr hCe
  have henergy : 0≤δ^2*(∑t∈Finset.range T,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀ r w t)‖^2):=by positivity
  refine ⟨hd.trans (mul_le_mul_of_nonneg_right hCdC hnon),?_⟩
  have hh:=mul_le_mul_of_nonneg_right hCeC henergy
  change _≤Ce*_ at he
  change _≤Ce*_ at hm
  exact he.trans (by nlinarith only [hm,hh])

end GramCov.RecordMeasure
