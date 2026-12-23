import Paper.FrozenRegressor
import Paper.StoppedBlockLeverage

set_option autoImplicit false
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak
open scoped BigOperators
namespace GramCov.FrozenTracking
open Paper002.Moment.BurstWindow GramCov.LocalEnergy

theorem reference_series_ratio (P B H : ℝ[X]) (R : PowerSeries ℝ)
    (hB : PowerSeries.constantCoeff (B : PowerSeries ℝ)≠0) :
    (P : PowerSeries ℝ)*R*(H : PowerSeries ℝ)⁻¹=
      ((B : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹)*((P : PowerSeries ℝ)*R*(B : PowerSeries ℝ)⁻¹) := by
  have hi:=PowerSeries.mul_inv_cancel (B : PowerSeries ℝ) hB
  calc
    _=((P : PowerSeries ℝ)*R*(H : PowerSeries ℝ)⁻¹)*((B : PowerSeries ℝ)*(B : PowerSeries ℝ)⁻¹):=by rw [hi,mul_one]
    _=_:=by ring

theorem actual_frozen_reference_series (p q : ℕ) (truth θ : Vec (p+(q+1))) (r : ℕ→ℝ)
    (htruth : truth (Fin.natAdd p 0)≠0) (hθ : θ (Fin.natAdd p 0)≠0) (i : Fin (p+(q+1))) :
    let B:=impulseInputPolynomial p q truth
    let H:=(1-impulseOutputPolynomial p q truth)*impulseInputPolynomial p q θ-
      B*((1-impulseOutputPolynomial p q θ)-1)
    PowerSeries.mk (fun n=>Paper002.closedPhi p q (fixedStateRun p q truth θ r 0 n) (r n) i)=
      ((B : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹)*
        PowerSeries.mk (fun n=>Paper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n) i) := by
  dsimp only
  let A:=1-impulseOutputPolynomial p q truth
  let B:=impulseInputPolynomial p q truth
  let Ah:=1-impulseOutputPolynomial p q θ
  let Bh:=impulseInputPolynomial p q θ
  let H:=A*Bh-B*(Ah-1)
  let P:=regressorReferencePolynomial p q A B i
  have hcoeff (u : Vec (p+(q+1))) (hu : u (Fin.natAdd p 0)≠0) :
      PowerSeries.mk (fun n=>Paper002.closedPhi p q (fixedStateRun p q truth u r 0 n) (r n) i)=
        (P : PowerSeries ℝ)*PowerSeries.mk r*
          (((A*impulseInputPolynomial p q u-B*((1-impulseOutputPolynomial p q u)-1) : ℝ[X]) : PowerSeries ℝ))⁻¹ := by
    ext n
    rw [PowerSeries.coeff_mk,fixed_regressor_transfer_identity p q truth u r 0 hu n]
    simp only [zero_signal_series,mul_zero,add_zero]
    rfl
  have hb : PowerSeries.constantCoeff (B : PowerSeries ℝ)≠0:=by
    simpa only [B,Polynomial.constantCoeff_coe,input_polynomial_ofFn,
      Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ q)] using htruth
  change PowerSeries.mk _=((B : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹)*PowerSeries.mk _
  rw [hcoeff θ hθ,hcoeff truth htruth]
  have ht : A*impulseInputPolynomial p q truth-B*((1-impulseOutputPolynomial p q truth)-1)=B:=by
    change A*B-B*(A-1)=B
    ring
  rw [ht]
  exact reference_series_ratio P B H (PowerSeries.mk r) hb

theorem actual_frozen_reference_convolution (p q : ℕ) (truth θ : Vec (p+(q+1))) (r : ℕ→ℝ)
    (htruth : truth (Fin.natAdd p 0)≠0) (hθ : θ (Fin.natAdd p 0)≠0) (N : ℕ) :
    let B:=impulseInputPolynomial p q truth
    let H:=(1-impulseOutputPolynomial p q truth)*impulseInputPolynomial p q θ-
      B*((1-impulseOutputPolynomial p q θ)-1)
    Paper002.closedPhi p q (fixedStateRun p q truth θ r 0 N) (r N)=
      ∑j∈Finset.range (N+1),
        PowerSeries.coeff (N-j) ((B : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹) •
          Paper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j) := by
  dsimp only
  ext i
  have hh:=congrArg (PowerSeries.coeff N) (actual_frozen_reference_series p q truth θ r htruth hθ i)
  rw [PowerSeries.coeff_mk,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hh
  rw [hh]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,PowerSeries.coeff_mk]
  rw [←Finset.sum_range_reflect _ (N+1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j≤N:=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel,Nat.sub_sub_self hjN]

theorem actual_projected_frozen_reference (p q d : ℕ) (truth θ : Vec (p+(q+1)))
    (Γ : Matrix (Fin (p+(q+1))) (Fin d) ℝ) (r : ℕ→ℝ)
    (htruth : truth (Fin.natAdd p 0)≠0) (hθ : θ (Fin.natAdd p 0)≠0) (N : ℕ) :
    let B:=impulseInputPolynomial p q truth
    let H:=(1-impulseOutputPolynomial p q truth)*impulseInputPolynomial p q θ-
      B*((1-impulseOutputPolynomial p q θ)-1)
    Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth θ r 0 N) (r N)=
      ∑j∈Finset.range (N+1),
        PowerSeries.coeff (N-j) ((B : PowerSeries ℝ)*(H : PowerSeries ℝ)⁻¹) •
          (Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)) := by
  dsimp only
  rw [actual_frozen_reference_convolution p q truth θ r htruth hθ N]
  ext i
  simp only [Matrix.mulVec, dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

end GramCov.FrozenTracking
