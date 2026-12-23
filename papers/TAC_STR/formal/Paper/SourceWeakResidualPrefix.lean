import Paper.BurstWeakSourceEnergy
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Polynomial PowerSeries MeasureTheory Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow

-- The original pre-burst residual energy does not require estimates to lie in the later stability ball.
theorem source_actual_weak_residual_prefix (p q k : ℕ) (truth : Paper002.Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hD : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z D≠0) (hdk : D.natDegree≤k) :
    ∃(c : ℕ→ℝ) (C : ℝ),1≤C ∧ Summable (fun n=>|c n|) ∧
      (D:PowerSeries ℝ)*PowerSeries.mk c=1 ∧
      ∀(s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ),
      let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
      let qd:=initialKnownWeakSignal D c qsig (natInnovationSignal r)
      let qe:=residualWeakSignal c (actualWeakResidual D qsig r)
      (∀t : ℤ,qsig t=qd t+qe t) ∧
      (∀t<0,qd t=qsig t ∧ qe t=0) ∧
      ∀T : ℕ,(∀n<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w n)≠0)→
      (∑t∈Finset.range T,‖WithLp.toLp 2 (fun i : Fin (k+1)=>qd ((t:ℤ)-(i:ℤ)))‖^2)≤
        C*(‖WithLp.toLp 2 (weakEndState qsig 0 k)‖^2+∑t∈Finset.range T,(r t)^2) ∧
      (∑t∈Finset.range T,‖WithLp.toLp 2 (fun i : Fin (k+1)=>qe ((t:ℤ)-(i:ℤ)))‖^2)≤
        C*(∑t∈Finset.range T,(Paper002.closedResidual p q truth s₀ r w t)^2) := by
  obtain ⟨c,hc0,hc,hgeom,hinv⟩:=minimum_phase_causal_inverse D hD
  obtain ⟨Cd,hCd,hknown⟩:=initially_known_weak_lag_energy D c hc k hdk
  let Ce:=(k+1:ℕ)*(∑'n,|c n|)^2
  let C:=max 1 (max Cd Ce)
  have hCdC : Cd≤C:=(le_max_left _ _).trans (le_max_right _ _)
  have hCeC : Ce≤C:=(le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c,C,le_max_left _ _,hc,hinv,?_⟩
  intro s₀ r w
  dsimp only
  let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
  have hsplit:=source_actual_weak_split p q truth D Ac Bc c hinv s₀ r w
  refine ⟨fun t=>congrFun hsplit t,fun t ht=>⟨initial_known_weak_negative_history D c qsig _ t ht,
    residual_weak_negative_history c _ t ht⟩,?_⟩
  intro T hgain
  have hd:=hknown qsig (natInnovationSignal r) T
  simp only [nat_innovation_signal_ofNat] at hd
  have he:=residual_weak_lag_energy c hc (actualWeakResidual D qsig r) k T
  have hres (n : ℕ) (hn : n<T) : actualWeakResidual D qsig r (n:ℤ)=Paper002.closedResidual p q truth s₀ r w n:=by
    rw [source_actual_weak_residual_identity p q truth D Ac Bc hmodelA hmodelB s₀ r w n (hgain n hn)]
    have hce:=Paper002.closed_ce p q (Paper002.closedRun p q truth s₀ r w n) (r n) (hgain n hn)
    change Paper002.closedTrajectory p q truth s₀ r w n ⬝ᵥ(Paper002.closedRun p q truth s₀ r w n).1.1=r n at hce
    rw [dotProduct_sub,hce]
    rfl
  have heq : (∑t∈Finset.range T,(actualWeakResidual D qsig r (t:ℤ))^2)=
      ∑t∈Finset.range T,(Paper002.closedResidual p q truth s₀ r w t)^2:=by
    apply Finset.sum_congr rfl
    intro t ht
    rw [hres t (Finset.mem_range.mp ht)]
  change _≤Ce*(∑t∈Finset.range T,(actualWeakResidual D qsig r (t:ℤ))^2) at he
  rw [heq] at he
  refine ⟨hd.trans (mul_le_mul_of_nonneg_right hCdC (by positivity)),?_⟩
  exact he.trans (mul_le_mul_of_nonneg_right hCeC (Finset.sum_nonneg (fun _ _=>sq_nonneg _)))

end GramCov.RecordMeasure
