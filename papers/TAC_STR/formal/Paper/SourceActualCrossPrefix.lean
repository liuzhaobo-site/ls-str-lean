import Paper.SourceCrossDecomposition
import Paper.SourceWeakResidualPrefix
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix Polynomial PowerSeries MeasureTheory Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow

theorem source_actual_cross_prefix_energy (p q k : ℕ) (truth : Paper002.Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hD : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z D≠0) (hdk : D.natDegree≤k) :
    ∃(c : ℕ→ℝ) (C : ℝ),1≤C ∧ Summable (fun n=>|c n|) ∧
      (D:PowerSeries ℝ)*PowerSeries.mk c=1 ∧
      ∀(m : ℕ) (Z : Matrix (Fin m) (Fin (k+1)) ℝ)
      (z ξ : ℕ→Fin m→ℝ) (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ),
      let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
      let qd:=initialKnownWeakSignal D c qsig (natInnovationSignal r)
      let ψ:=fun t : ℕ=>fun i : Fin (k+1)=>qsig ((t:ℤ)-(i:ℤ))
      let ψd:=fun t : ℕ=>fun i : Fin (k+1)=>qd ((t:ℤ)-(i:ℤ))
      ∀T : ℕ,(∀n<T,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w n)≠0)→
      ‖GramCov.euclideanOperator (Z+∑t∈Finset.range T,Matrix.vecMulVec (z t+ξ t) (ψ t))‖^2≤
      4*(‖GramCov.euclideanOperator Z‖^2+
        ‖GramCov.euclideanOperator (∑t∈Finset.range T,Matrix.vecMulVec (z t) (ψd t))‖^2+
        (∑t∈Finset.range T,‖WithLp.toLp 2 (z t)‖^2)*(C*∑t∈Finset.range T,(Paper002.closedResidual p q truth s₀ r w t)^2)+
        (∑t∈Finset.range T,‖WithLp.toLp 2 (ξ t)‖^2)*
          (2*C*(‖WithLp.toLp 2 (weakEndState qsig 0 k)‖^2+
            (∑t∈Finset.range T,(r t)^2)+(∑t∈Finset.range T,(Paper002.closedResidual p q truth s₀ r w t)^2)))) := by
  obtain ⟨c,C,hC,hc,hinv,hbound⟩:=source_actual_weak_residual_prefix p q k truth D Ac Bc hmodelA hmodelB hD hdk
  refine ⟨c,C,hC,hc,hinv,?_⟩
  intro m Z z ξ s₀ r w
  dsimp only
  let qsig:=polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)
  let qd:=initialKnownWeakSignal D c qsig (natInnovationSignal r)
  let qe:=residualWeakSignal c (actualWeakResidual D qsig r)
  let v:=fun t : ℕ=>fun i : Fin (k+1)=>qd ((t:ℤ)-(i:ℤ))
  let e:=fun t : ℕ=>fun i : Fin (k+1)=>qe ((t:ℤ)-(i:ℤ))
  obtain ⟨hsplit,hneg,henergy⟩:=hbound s₀ r w
  intro T hgain
  obtain ⟨hd,he⟩:=henergy T hgain
  have hψ (t : ℕ) : (fun i : Fin (k+1)=>qsig ((t:ℤ)-(i:ℤ)))=v t+e t:=by
    funext i
    exact hsplit _
  change ‖GramCov.euclideanOperator (Z+∑t∈Finset.range T,
    Matrix.vecMulVec (z t+ξ t) (fun i : Fin (k+1)=>qsig ((t:ℤ)-(i:ℤ))))‖^2≤_
  simp_rw [hψ]
  have hh:=cross_prefix_operator_energy Z z ξ v e T
  have hv:=preburst_vector_prefix_add_energy v e T
  have htotal : (∑t∈Finset.range T,‖WithLp.toLp 2 (v t+e t)‖^2)≤
      2*C*(‖WithLp.toLp 2 (weakEndState qsig 0 k)‖^2+
        (∑t∈Finset.range T,(r t)^2)+(∑t∈Finset.range T,(Paper002.closedResidual p q truth s₀ r w t)^2)):=by
    calc
      _≤2*((C*(‖WithLp.toLp 2 (weakEndState qsig 0 k)‖^2+∑t∈Finset.range T,(r t)^2))+
        C*∑t∈Finset.range T,(Paper002.closedResidual p q truth s₀ r w t)^2) :=
        hv.trans (mul_le_mul_of_nonneg_left (add_le_add hd he) (by norm_num))
      _=_ := by ring
  have hz0 : 0≤∑t∈Finset.range T,‖WithLp.toLp 2 (z t)‖^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hξ0 : 0≤∑t∈Finset.range T,‖WithLp.toLp 2 (ξ t)‖^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hze:=mul_le_mul_of_nonneg_left he hz0
  have hξ:=mul_le_mul_of_nonneg_left htotal hξ0
  change _≤4*(‖GramCov.euclideanOperator Z‖^2+‖GramCov.euclideanOperator (∑t∈Finset.range T,Matrix.vecMulVec (z t) (v t))‖^2+_+_)
  linarith

end GramCov.RecordMeasure
