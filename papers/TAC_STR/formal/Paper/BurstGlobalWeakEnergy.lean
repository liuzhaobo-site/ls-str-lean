import Paper.BurstWeakSourceEnergy
import Paper.BurstRestartKernel
import Paper.SourceCanonicalBall
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.SourceWeak GramCov.FrozenTracking Paper002.Moment.BurstWindow

-- latex/main.tex:1041-1048. Global q is shifted with its full recorded negative history.
theorem source_global_weak_residual_identity (p q : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N n : ℕ)
    (hg : Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w (N+n))≠0) :
    let qglobal:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
    actualWeakResidual D (fun u : ℤ=>qglobal ((N:ℤ)+u)) (fun j=>r (N+j)) (n:ℤ)=
      Paper002.closedTrajectory p q truth s₀ r w (N+n) ⬝ᵥ
        (truth-(Paper002.closedRun p q truth s₀ r w (N+n)).1.1) := by
  dsimp only
  unfold actualWeakResidual
  simp only [Pi.sub_apply,nat_innovation_signal_ofNat]
  change polynomialFilter D (translateSignal (N:ℤ)
    (polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ r w))) (n:ℤ)-r (N+n)=_
  rw [polynomial_filter_translate]
  have hh:=source_actual_weak_error_equation p q truth D Ac Bc hmodelA hmodelB s₀ r w (N+n) hg
  simp only [Nat.cast_add] at hh
  rw [hh]
  ring

theorem source_global_weak_residual_canonical_energy (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N T : ℕ) (Δ : ℝ) (hΔ : 0≤Δ)
    (hgain : ∀n<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w (N+n))≠0)
    (hcan : ∀n<T,‖WithLp.toLp 2 (coordinateVector (canonicalError p q m k truth
      (Paper002.closedRun p q truth s₀ r w (N+n)).1.1 Ac Bc S W hbij))‖^2≤Δ) :
    let qglobal:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
    (∑n∈Finset.range T,(actualWeakResidual D (fun u : ℤ=>qglobal ((N:ℤ)+u))
      (fun j=>r (N+j)) (n:ℤ))^2)≤
      ‖GramCov.euclideanOperator (sourceCoordinateMatrix p q m k Ac Bc S W)‖^2*Δ*
        (∑n∈Finset.range T,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀ r w (N+n))‖^2) := by
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hnT:=Finset.mem_range.mp hn
  rw [source_global_weak_residual_identity p q truth D Ac Bc hmodelA hmodelB s₀ r w N n (hgain n hnT)]
  have hcs:=GramCov.dot_square_le_energy (Paper002.closedTrajectory p q truth s₀ r w (N+n))
    (truth-(Paper002.closedRun p q truth s₀ r w (N+n)).1.1)
  have hnorm (x : Vec (p+(q+1))) : (∑i,x i^2)=‖WithLp.toLp 2 x‖^2:=by
    simp only [EuclideanSpace.norm_sq_eq,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
  rw [hnorm,hnorm] at hcs
  have hh:=GramCov.Nonexit.source_canonical_error_physical_bound p q m k truth
    (Paper002.closedRun p q truth s₀ r w (N+n)).1.1 Ac Bc S W hbij
  have hs:=pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [mul_pow] at hs
  have hm:=mul_le_mul_of_nonneg_left (hcan n hnT)
    (sq_nonneg ‖GramCov.euclideanOperator (sourceCoordinateMatrix p q m k Ac Bc S W)‖)
  have herr : ‖WithLp.toLp 2 (truth-(Paper002.closedRun p q truth s₀ r w (N+n)).1.1)‖^2≤
      ‖GramCov.euclideanOperator (sourceCoordinateMatrix p q m k Ac Bc S W)‖^2*Δ:=by
    simpa only [WithLp.toLp_sub,norm_sub_rev] using hs.trans hm
  have hprod:=mul_le_mul_of_nonneg_left herr
    (sq_nonneg ‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀ r w (N+n))‖)
  exact hcs.trans (by nlinarith only [hprod])

theorem source_global_weak_energy_decomposition (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hD : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z D≠0) (hdk : D.natDegree≤k)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) :
    ∃(cD : ℕ → ℝ) (C : ℝ),1≤C ∧ Summable (fun n=>|cD n|) ∧
      (D:PowerSeries ℝ)*PowerSeries.mk cD=1 ∧
      ∀(s₀ : ClosedState p q) (r w : ℕ → ℝ) (N T : ℕ) (Δ : ℝ),0≤Δ →
      let qglobal:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
        polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
      let qsig:=fun u : ℤ=>qglobal ((N:ℤ)+u)
      let ψd:=fun (t : ℕ)=>fun i : Fin (k+1)=>initialKnownWeakSignal D cD qsig
        (natInnovationSignal (fun j=>r (N+j))) ((t:ℤ)-(i:ℤ))
      let ψe:=fun (t : ℕ)=>fun i : Fin (k+1)=>residualWeakSignal cD
        (actualWeakResidual D qsig (fun j=>r (N+j))) ((t:ℤ)-(i:ℤ))
      (∀t : ℕ,(fun i : Fin (k+1)=>qglobal (((N+t:ℕ):ℤ)-(i:ℤ)))=ψd t+ψe t) ∧
      ((∀n<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w (N+n))≠0) →
      (∀n<T,‖WithLp.toLp 2 (coordinateVector (canonicalError p q m k truth
        (Paper002.closedRun p q truth s₀ r w (N+n)).1.1 Ac Bc S W hbij))‖^2≤Δ) →
      (∑t∈Finset.range T,‖WithLp.toLp 2 (ψd t)‖^2)≤
        C*(‖WithLp.toLp 2 (weakEndState qglobal N k)‖^2+∑t∈Finset.range T,(r (N+t))^2) ∧
      (∑t∈Finset.range T,‖WithLp.toLp 2 (ψe t)‖^2)≤
        C*Δ*(∑t∈Finset.range T,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀ r w (N+t))‖^2)) := by
  obtain ⟨cD,hc0,hc,hgeom,hinv⟩:=minimum_phase_causal_inverse D hD
  obtain ⟨Cd,hCd,hknown⟩:=initially_known_weak_lag_energy D cD hc k hdk
  let Ce:=(k+1:ℕ)*(∑'n,|cD n|)^2*‖GramCov.euclideanOperator (sourceCoordinateMatrix p q m k Ac Bc S W)‖^2
  let C:=max 1 (max Cd Ce)
  have hC : 1≤C:=le_max_left _ _
  have hCdC : Cd≤C:=(le_max_left _ _).trans (le_max_right _ _)
  have hCeC : Ce≤C:=(le_max_right _ _).trans (le_max_right _ _)
  refine ⟨cD,C,hC,hc,hinv,?_⟩
  intro s₀ r w N T Δ hΔ
  dsimp only
  let qglobal:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
    polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
  let qsig:=fun u : ℤ=>qglobal ((N:ℤ)+u)
  have hsplit:=actual_weak_known_decomposition D cD qsig (natInnovationSignal (fun j=>r (N+j)))
    (actualWeakResidual D qsig (fun j=>r (N+j))) hinv (actual_weak_residual_equation D qsig (fun j=>r (N+j)))
  refine ⟨?_,?_⟩
  · intro t
    funext i
    have hh:=congrFun hsplit ((t:ℤ)-(i:ℤ))
    change qglobal (((N+t:ℕ):ℤ)-(i:ℤ))=_
    have he : qglobal (((N+t:ℕ):ℤ)-(i:ℤ))=qsig ((t:ℤ)-(i:ℤ)):=by
      dsimp only [qsig]
      congr 1
      push_cast
      ring
    exact he.trans hh
  · intro hgain hcan
    have hd:=hknown qsig (natInnovationSignal (fun j=>r (N+j))) T
    have hwe : weakEndState qsig 0 k=weakEndState qglobal N k:=by
      funext i
      dsimp only [weakEndState,qsig]
      congr 1
      push_cast
      ring
    simp only [nat_innovation_signal_ofNat,hwe] at hd
    have hnon : 0≤‖WithLp.toLp 2 (weakEndState qglobal N k)‖^2+∑t∈Finset.range T,(r (N+t))^2:=by positivity
    have he:=residual_weak_lag_energy cD hc (actualWeakResidual D qsig (fun j=>r (N+j))) k T
    have hr:=source_global_weak_residual_canonical_energy p q m k truth D Ac Bc hmodelA hmodelB S W hbij s₀ r w N T Δ hΔ hgain hcan
    have hm:=mul_le_mul_of_nonneg_left hr (by positivity : 0≤(k+1:ℕ)*(∑'n,|cD n|)^2)
    have henergy : 0≤Δ*(∑t∈Finset.range T,‖WithLp.toLp 2 (Paper002.closedTrajectory p q truth s₀ r w (N+t))‖^2):=by positivity
    refine ⟨hd.trans (mul_le_mul_of_nonneg_right hCdC hnon),?_⟩
    have hh:=mul_le_mul_of_nonneg_right hCeC henergy
    exact he.trans (by dsimp only [Ce] at hh; nlinarith only [hm,hh])

end GramCov.RecordMeasure
