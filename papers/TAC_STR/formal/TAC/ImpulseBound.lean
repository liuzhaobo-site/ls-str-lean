import TAC.ArxIdentity
import TAC.Theta
import TAC.FilterBudget
namespace TAC
open Polynomial Paper002 Matrix Paper002.Moment.BurstWindow
set_option maxHeartbeats 400000
-- main.tex 288–310, 358–376. Absolute coefficient sum for a stable rational transfer.
theorem impulse_bound (m : ℕ) (P : ℝ[X]) (hp : P.natDegree ≤ m)
    (c : ℕ → ℝ) (hc : Summable fun i => |c i|) :
    let f := fun n => PowerSeries.coeff n (PowerSeries.mk c * (P : PowerSeries ℝ))
    Summable (fun n => |f n|) ∧
      (∑' n, |f n|)^2 ≤ (∑' n, |c n|)^2 * ((m:ℝ)+1) * coordinateSquare (coeffVector m P) := by
  intro f
  have hz (i) (hi : i ∉ Finset.range (m+1)) : |P.coeff i| = 0 := by
    rw [coeff_eq_zero_of_natDegree_lt (by simp at hi; omega),abs_zero]
  have hs : Summable (fun i => |P.coeff i|) := summable_of_ne_finset_zero hz
  have h : Summable (fun x : ℕ × ℕ => |c x.1| * |P.coeff x.2|) := Summable.mul_of_nonneg hc hs (fun i => abs_nonneg _) (fun i => abs_nonneg _)
  have hu := summable_sum_mul_antidiagonal_of_summable_mul (f:=fun n => |c n|) (g:=fun n => |P.coeff n|) h
  have hd (n) : |f n| ≤ ∑ x ∈ Finset.antidiagonal n, |c x.1| * |P.coeff x.2| := by
    unfold f
    rw [PowerSeries.coeff_mul]
    simpa [abs_mul] using Finset.abs_sum_le_sum_abs
      (fun x : ℕ × ℕ => c x.1 * P.coeff x.2) (Finset.antidiagonal n)
  have hf := hu.of_nonneg_of_le (fun i => abs_nonneg _) hd
  refine ⟨hf,?_⟩
  have hx := hf.tsum_le_tsum hd hu
  rw [← hc.tsum_mul_tsum_eq_tsum_sum_antidiagonal hs h,tsum_eq_sum hz] at hx
  refine (pow_le_pow_left₀ (tsum_nonneg fun i => abs_nonneg _) hx 2).trans ?_
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hq := dot_square_coordinate_bound (fun _ : Fin (m+1) => (1:ℝ))
    (fun i => |P.coeff i.val|)
  rw [← Fin.sum_univ_eq_sum_range (fun i => |P.coeff i|)]
  simpa [dotProduct,coordinateSquare,coeffVector] using hq
end TAC
