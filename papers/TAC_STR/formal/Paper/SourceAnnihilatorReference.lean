import Paper.SourceAnnihilatorCompatibility
import Paper.SourceReferenceGram
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators
namespace GramCov.LocalEnergy
open Paper002.Moment.BurstWindow GramCov.RecordMeasure

theorem source_annihilator_reference_identity (p q m k : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc) (hb : truth (Fin.natAdd p 0)≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m) (r : ℕ→ℝ) (n : ℕ) :
    let T:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
    let rr:=fun j=>(sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
    frozenComparisonReference p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T (natInnovationSignal r) (n:ℤ)=
      fun i=>polynomialFilter (D*Bc) (natInnovationSignal (fun j=>rr j i)) (n:ℤ) := by
  dsimp only
  let T:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
  let G:=((signedParameterEquiv p (q+1)).toLinearMap.comp T).toMatrix'
  let Y:=fixedOutputSignal p q truth truth r 0
  let U:=fixedInputSignal p q truth truth r 0
  let v:=fun z=>Gᵀ*ᵥsignalRegressor p (q+1) Y U z
  have hY : Y=GramCov.RecordMeasure.causalSignal r:=GramCov.RecordMeasure.source_true_reference_output_signal p q truth hb r
  have hBU : polynomialFilter (D*Bc) U=polynomialFilter (1+D*Ac) (GramCov.RecordMeasure.causalSignal r):=by
    rw [←hY]
    funext t
    by_cases ht : 0≤t
    · obtain ⟨j,rfl⟩:=Int.eq_ofNat_of_zero_le ht
      have hh:=fixed_signal_plant_equation p q truth truth r 0 j
      simpa only [hmodelA,hmodelB,Pi.zero_apply,add_zero] using hh.symm
    · rw [zero_prehistory_polynomial_filter _ _ (fixed_input_negative p q truth truth r 0) t (by omega),
        zero_prehistory_polynomial_filter _ _ (fixed_output_negative p q truth truth r 0) t (by omega)]
  have hv (z : ℤ) (i : Fin (m+(k+1))) : v z i=natInnovationSignal (fun j=>((sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*ᵥ
      Paper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)) i) z:=by
    cases z with
    | ofNat j=>
      have hh:=GramCov.RecordMeasure.source_actual_reference_signal_row p q m k truth Ac Bc S W r j
      exact congrFun hh i
    | negSucc j=>
      have hs : signalRegressor p (q+1) Y U (Int.negSucc j)=0:=by
        ext a
        cases a with
        | inl h=>exact fixed_output_negative p q truth truth r 0 _ (by omega)
        | inr h=>exact fixed_input_negative p q truth truth r 0 _ (by omega)
      simp [v,hs,natInnovationSignal]
  have hh:=GramCov.RecordMeasure.source_reference_filtered_identity p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) G Y U
    (GramCov.RecordMeasure.causalSignal r) hY hBU (n:ℤ)
  change (Gᵀ*ᵥ(fun a=>polynomialFilter (rawReferencePolynomial p (q+1) (1+D*Ac) (D*Bc) a) (GramCov.RecordMeasure.causalSignal r) (n:ℤ)))=_
  rw [hh]
  ext i
  apply congrArg (fun f : Signal=>polynomialFilter (D*Bc) f (n:ℤ))
  exact funext (fun z=>hv z i)
end GramCov.LocalEnergy
