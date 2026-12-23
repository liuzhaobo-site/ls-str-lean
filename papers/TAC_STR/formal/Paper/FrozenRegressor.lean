import Paper.FrozenHistorySeries

set_option autoImplicit false
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak
open scoped BigOperators
namespace GramCov.FrozenTracking
open Paper002.Moment.BurstWindow

theorem zero_signal_series : PowerSeries.mk (0 : ℕ→ℝ)=0 := by
  ext n
  simp only [PowerSeries.coeff_mk,Pi.zero_apply,map_zero]

noncomputable def regressorSeries (p q : ℕ) (Y U : PowerSeries ℝ) : Fin (p+(q+1))→PowerSeries ℝ:=
  Fin.append (fun i : Fin p=>PowerSeries.X^(i.val+1)*Y)
    (fun i : Fin (q+1)=>PowerSeries.X^i.val*U)

noncomputable def regressorReferencePolynomial (p q : ℕ) (A B : ℝ[X]) : Fin (p+(q+1))→ℝ[X]:=
  Fin.append (fun i : Fin p=>Polynomial.X^(i.val+1)*B)
    (fun i : Fin (q+1)=>Polynomial.X^i.val*A)

noncomputable def regressorNoisePolynomial (p q : ℕ) (Ah Bh : ℝ[X]) : Fin (p+(q+1))→ℝ[X]:=
  Fin.append (fun i : Fin p=>Polynomial.X^(i.val+1)*Bh)
    (fun i : Fin (q+1)=>Polynomial.X^i.val*(Ah-1))

theorem fixed_regressor_series_identity (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ→ℝ) (n : ℕ) :
    Paper002.closedPhi p q (fixedStateRun p q truth θ r w n) (r n)=
      fun i=>PowerSeries.coeff n (regressorSeries p q
        (PowerSeries.mk (fun j : ℕ=>fixedOutputSignal p q truth θ r w (j:ℤ)))
        (PowerSeries.mk (fun j : ℕ=>fixedInputSignal p q truth θ r w (j:ℤ))) i) := by
  have hy : ∀j<0,fixedOutputSignal p q truth θ r w j=0:=by
    intro j hj
    cases j with
    | ofNat n=>change (n:ℤ)<0 at hj;omega
    | negSucc n=>rfl
  have hu : ∀j<0,fixedInputSignal p q truth θ r w j=0:=by
    intro j hj
    cases j with
    | ofNat n=>change (n:ℤ)<0 at hj;omega
    | negSucc n=>rfl
  rw [fixed_regressor_signal_coordinates]
  ext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp only [regressorSeries,Fin.append_left]
    rw [causal_lag_coefficient _ hy]
    congr 1
    push_cast
    ring
  · simp only [regressorSeries,Fin.append_right]
    rw [causal_lag_coefficient _ hu]

theorem fixed_regressor_transfer_identity (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ→ℝ)
    (hθ : θ (Fin.natAdd p 0)≠0) (n : ℕ) :
    let A:=1-impulseOutputPolynomial p q truth
    let B:=impulseInputPolynomial p q truth
    let Ah:=1-impulseOutputPolynomial p q θ
    let Bh:=impulseInputPolynomial p q θ
    let H:=A*Bh-B*(Ah-1)
    Paper002.closedPhi p q (fixedStateRun p q truth θ r w n) (r n)=
      fun i=>PowerSeries.coeff n
        (((regressorReferencePolynomial p q A B i : PowerSeries ℝ)*PowerSeries.mk r+
          (regressorNoisePolynomial p q Ah Bh i : PowerSeries ℝ)*PowerSeries.mk w)*(H : PowerSeries ℝ)⁻¹) := by
  dsimp only
  have hh:=actual_fixed_series_solution p q truth θ r w hθ
  dsimp only at hh
  rw [fixed_regressor_series_identity]
  ext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  all_goals simp only [regressorSeries,regressorReferencePolynomial,regressorNoisePolynomial,
    Fin.append_left,Fin.append_right,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
  · rw [hh.1]
    congr 1
    ring
  · rw [hh.2]
    congr 1
    ring

theorem frozen_regressor_additive_split (p q : ℕ) (truth θ : Vec (p+(q+1)))
    (r w : ℕ→ℝ) (hθ : θ (Fin.natAdd p 0)≠0) (n : ℕ) :
    Paper002.closedPhi p q (fixedStateRun p q truth θ r w n) (r n)=
      Paper002.closedPhi p q (fixedStateRun p q truth θ r 0 n) (r n)+
        Paper002.closedPhi p q (fixedStateRun p q truth θ 0 w n) 0 := by
  have hn:=fixed_regressor_transfer_identity p q truth θ 0 w hθ n
  simp only [Pi.zero_apply] at hn
  rw [fixed_regressor_transfer_identity p q truth θ r w hθ,
    fixed_regressor_transfer_identity p q truth θ r 0 hθ,hn]
  ext i
  simp only [Pi.add_apply,zero_signal_series,mul_zero,add_zero,zero_add,add_mul,map_add]

end GramCov.FrozenTracking
