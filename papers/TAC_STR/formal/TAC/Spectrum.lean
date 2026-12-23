import Paper.SmallestEigenvalueMeasurable
import Paper.BurstInformationNorm
import LegacyPaper002.BurstGram
open Paper002 Paper002.Moment.BurstWindow GramCov.FirCooling Matrix Filter Asymptotics
namespace TAC
-- main.tex 195, 274. No assumed growth of the minimum eigenvalue.
theorem spectral_control {d : ℕ} (hd : 0 < d) (A : Mat d) (hA : A.PosDef) (φ : ℕ → Vec d) :
    let M := information A φ
    let L := fun n => smallestEigenvalue hd (M n) (information_positive_all A φ hA n).isHermitian
    let D := fun n => Real.log (1 + ‖GramCov.euclideanOperator (M n)‖ / L n)
    Monotone L ∧ (∀ n, 0 ≤ D n) ∧ D =O[atTop] (fun n => Real.log (Real.exp 1 + regressorEnergy φ n)) := by
  intro M L D
  have hp (n : ℕ) : 0 < L n := smallest_eigenvalue_positive hd _ _ (information_positive_all A φ hA n)
  have hm : Monotone L := by
    intro i j hij
    apply smallest_eigenvalue_quadratic_lower
    intro x
    rw [← coordinate_square_euclidean]
    refine (smallest_eigenvalue_quadratic_bound hd _ (information_positive_all A φ hA i).isHermitian x).trans ?_
    rw [information_quadratic,information_quadratic]
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (fun _ _ _ => sq_nonneg _))
  have hn (n : ℕ) : 0 ≤ D n := Real.log_nonneg
    (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (hp n).le))
  refine ⟨hm,hn,?_⟩
  let C := 1 + (d:ℝ)*(matrixAbsSum A + 1)/L 0
  have ha : 0 ≤ matrixAbsSum A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc : 1 ≤ C := le_add_of_nonneg_right (div_nonneg (by positivity) (hp 0).le)
  have hc' : 0 < C := by linarith
  apply IsBigO.of_bound (Real.log C + 1)
  filter_upwards with n
  let r := regressorEnergy φ n
  have hr : 1 ≤ r := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hr' : 0 < r := by linarith
  have he := Real.exp_pos 1
  have hlog : 1 ≤ Real.log (Real.exp 1 + r) := by
    simpa using Real.log_le_log he (le_add_of_nonneg_right hr'.le)
  have hu : ‖GramCov.euclideanOperator (M n)‖ ≤ (d:ℝ)*((matrixAbsSum A+1)*r) := by
    apply GramCov.RecordMeasure.positive_operator_norm_quadratic_bound _
      (information_positive_all A φ hA n).posSemidef _ (by positivity)
    intro x
    rw [← coordinate_square_euclidean,information_quadratic]
    have hs := Finset.sum_le_sum (s := Finset.range n) fun j _ => dot_square_coordinate_bound (φ j) x
    rw [← Finset.sum_mul] at hs
    have hx : 0 ≤ coordinateSquare x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hr1 : matrixAbsSum A + ∑ j ∈ Finset.range n, coordinateSquare (φ j) ≤
        (matrixAbsSum A+1)*r := by
      have h := mul_le_mul_of_nonneg_left hr ha
      unfold r regressorEnergy at *
      nlinarith
    exact (add_le_add (quadratic_coordinate_bound A x) hs).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hr1 hx)
  have hh : 1 + ‖GramCov.euclideanOperator (M n)‖ / L n ≤ C*(Real.exp 1+r) := by
    have hu' := (div_le_div_of_nonneg_left (norm_nonneg (GramCov.euclideanOperator (M n))) (hp 0) (hm (Nat.zero_le n))).trans (div_le_div_of_nonneg_right hu (hp 0).le)
    rw [← mul_assoc,mul_div_right_comm] at hu'
    have h : C*r ≤ C*(Real.exp 1+r) := by nlinarith
    apply le_trans _ h
    unfold C
    nlinarith
  rw [Real.norm_of_nonneg (hn n),Real.norm_of_nonneg (show 0 ≤ Real.log (Real.exp 1+r) by linarith)]
  refine (Real.log_le_log (by have := hp n; positivity) hh).trans ?_
  rw [Real.log_mul hc'.ne' (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hlog (Real.log_nonneg hc)]
end TAC
