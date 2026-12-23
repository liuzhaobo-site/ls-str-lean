import Paper.FrozenSolution
import Paper.ActualReferenceDerivative

set_option autoImplicit false
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak
open scoped BigOperators
namespace GramCov.FrozenTracking
open Paper002.Moment.BurstWindow GramCov.FrozenDerivative

noncomputable def historyVector (p q : ℕ) (h : FiniteHistory p q) : Vec (p+(q+1)):=Fin.append h.1 h.2

noncomputable def historySeries (p l : ℕ) (Y U : PowerSeries ℝ) : Fin (p+l)→PowerSeries ℝ:=
  Fin.append (fun i : Fin p=>(PowerSeries.X^i.val)*Y) (fun i : Fin l=>(PowerSeries.X^i.val)*U)

theorem causal_lag_coefficient (f : Signal) (hf : ∀j<0,f j=0) (n i : ℕ) :
    PowerSeries.coeff n (PowerSeries.X^i*PowerSeries.mk (fun j : ℕ=>f (j:ℤ)))=f ((n:ℤ)-(i:ℤ)) := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hi : i≤n
  · rw [if_pos hi,PowerSeries.coeff_mk,Int.ofNat_sub hi]
  · rw [if_neg hi,hf _ (by omega)]

theorem fixed_history_series_identity (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ) (n : ℕ) :
    historyVector p q (frozenHistory p q truth θ r w (n+1))=
      fun i=>PowerSeries.coeff n (historySeries p (q+1)
        (PowerSeries.mk (fun j : ℕ=>fixedOutputSignal p q truth θ r w (j:ℤ)))
        (PowerSeries.mk (fun j : ℕ=>fixedInputSignal p q truth θ r w (j:ℤ))) i) := by
  have hy : ∀j<0,fixedOutputSignal p q truth θ r w j=0 := by
    intro j hj
    cases j with
    | ofNat n => change (n:ℤ)<0 at hj;omega
    | negSucc n => rfl
  have hu : ∀j<0,fixedInputSignal p q truth θ r w j=0 := by
    intro j hj
    cases j with
    | ofNat n => change (n:ℤ)<0 at hj;omega
    | negSucc n => rfl
  rw [←fixed_state_frozen_history]
  ext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp only [historyVector,closedHistory,historySeries,Fin.append_left]
    rw [causal_lag_coefficient _ hy,←fixed_output_signal_history]
    congr 1
    push_cast
    ring
  · simp only [historyVector,closedHistory,historySeries,Fin.append_right]
    rw [causal_lag_coefficient _ hu,←fixed_input_signal_history]
    congr 1
    push_cast
    ring

theorem fixed_history_transfer_identity (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ)
    (hθ : θ (Fin.natAdd p 0)≠0) :
    let A:=1-impulseOutputPolynomial p q truth
    let B:=impulseInputPolynomial p q truth
    let Ah:=1-impulseOutputPolynomial p q θ
    let Bh:=impulseInputPolynomial p q θ
    let H:=A*Bh-B*(Ah-1)
    ∀ i : Fin (p+(q+1)),historySeries p (q+1)
      (PowerSeries.mk (fun j : ℕ=>fixedOutputSignal p q truth θ r w (j:ℤ)))
      (PowerSeries.mk (fun j : ℕ=>fixedInputSignal p q truth θ r w (j:ℤ))) i=
        ((physicalReferencePolynomials p (q+1) A B i : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹)*PowerSeries.mk r+
          physicalNoiseSeries p (q+1) A B Ah Bh i*PowerSeries.mk w := by
  dsimp only
  have hh:=actual_fixed_series_solution p q truth θ r w hθ
  dsimp only at hh
  intro i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp only [historySeries,physicalReferencePolynomials,physicalNoiseSeries,Fin.append_left,
      Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
    rw [hh.1]
    ring
  · simp only [historySeries,physicalReferencePolynomials,physicalNoiseSeries,Fin.append_right,
      Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
    rw [hh.2]
    ring

theorem actual_fixed_history_convolution (p q : ℕ) (truth θ : Vec (p+(q+1))) (r w : ℕ → ℝ)
    (hθ : θ (Fin.natAdd p 0)≠0) (n : ℕ) :
    let A:=1-impulseOutputPolynomial p q truth
    let B:=impulseInputPolynomial p q truth
    let Ah:=1-impulseOutputPolynomial p q θ
    let Bh:=impulseInputPolynomial p q θ
    let H:=A*Bh-B*(Ah-1)
    historyVector p q (frozenHistory p q truth θ r w (n+1))=
      ∑ j ∈ Finset.range (n+1),
        (r j • (fun i=>PowerSeries.coeff (n-j)
          ((physicalReferencePolynomials p (q+1) A B i : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹))+
        w j • (fun i=>PowerSeries.coeff (n-j) (physicalNoiseSeries p (q+1) A B Ah Bh i))) := by
  dsimp only
  rw [fixed_history_series_identity]
  ext i
  rw [fixed_history_transfer_identity p q truth θ r w hθ i]
  simp only [map_add,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib]
  congr 1 <;> rw [←Finset.sum_range_reflect _ (n+1)] <;>
    apply Finset.sum_congr rfl <;> intro j hj <;>
    have hjn : j≤n:=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  all_goals simp only [Nat.add_sub_cancel,Nat.sub_sub_self hjn];ring

end GramCov.FrozenTracking
