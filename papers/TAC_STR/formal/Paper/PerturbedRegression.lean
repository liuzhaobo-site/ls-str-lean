import Paper.EuclideanOperator

set_option autoImplicit false
namespace GramCov
open Matrix
open scoped BigOperators

theorem euclidean_operator_norm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq l] [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    ‖euclideanOperator (A*B)‖ ≤ ‖euclideanOperator A‖*‖euclideanOperator B‖ := by
  rw [euclidean_operator_mul]
  exact ContinuousLinearMap.opNorm_comp_le (euclideanOperator A) (euclideanOperator B)

theorem perturbed_regression_identity {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (W W₀ E : Matrix n n ℝ)
    (C₀ Z D : Matrix m n ℝ) (a : ℝ) (hW : IsUnit W.det) (hW₀ : IsUnit W₀.det)
    (hdef : W = W₀ + a • (1:Matrix n n ℝ) + E) :
    (C₀+Z+D)*W⁻¹ = C₀*W₀⁻¹*(1-(a • (1:Matrix n n ℝ)+E)*W⁻¹) + (Z+D)*W⁻¹ := by
  have hm : 1-(a • (1:Matrix n n ℝ)+E)*W⁻¹ = W₀*W⁻¹ := by
    have hh := Matrix.mul_nonsing_inv W hW
    nth_rw 1 [hdef] at hh
    rw [Matrix.add_mul, Matrix.add_mul] at hh
    rw [Matrix.add_mul]
    apply sub_eq_iff_eq_add.mpr
    simpa only [add_assoc] using hh.symm
  rw [hm, ← Matrix.mul_assoc, Matrix.mul_assoc C₀ W₀⁻¹ W₀,
    Matrix.nonsing_inv_mul W₀ hW₀, Matrix.mul_one]
  simp only [Matrix.add_mul]
  abel

set_option maxHeartbeats 800000 in
theorem perturbed_regression_norm_bound {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (W W₀ E : Matrix n n ℝ)
    (C₀ Z D : Matrix m n ℝ) (a L H K K₀ : ℝ)
    (hL : 0 < L) (ha : 0 ≤ a) (hH : H ≤ L/2)
    (hW : IsUnit W.det) (hW₀ : IsUnit W₀.det)
    (hdef : W = W₀ + a • (1:Matrix n n ℝ) + E)
    (hE : ‖euclideanOperator E‖ + ‖euclideanOperator D‖ ≤ H)
    (hZ : ‖euclideanOperator Z‖ ≤ K₀*L)
    (hC : ‖euclideanOperator (C₀*W₀⁻¹)‖ ≤ K)
    (hi : ‖euclideanOperator W⁻¹‖ ≤ 1/(L+a)) :
    ‖euclideanOperator ((C₀+Z+D)*W⁻¹)‖ ≤ 2*K+K₀+1/2 := by
  have hden : 0 < L+a := by linarith
  have hH0 : 0 ≤ H := le_trans (add_nonneg (norm_nonneg _) (norm_nonneg _)) hE
  have hK : 0 ≤ K := (norm_nonneg _).trans hC
  have hK₀ : 0 ≤ K₀ := by nlinarith [norm_nonneg (euclideanOperator Z)]
  have hE0 : ‖euclideanOperator E‖ ≤ H := by linarith [norm_nonneg (euclideanOperator D)]
  have hD0 : ‖euclideanOperator D‖ ≤ H := by linarith [norm_nonneg (euclideanOperator E)]
  have hU : ‖euclideanOperator (a • (1:Matrix n n ℝ)+E)‖ ≤ a+H := by
    rw [euclidean_operator_add, euclidean_operator_smul, euclidean_operator_one]
    calc
      _ ≤ ‖a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)‖ + ‖euclideanOperator E‖ := norm_add_le _ _
      _ ≤ a+H := by
        rw [norm_smul, Real.norm_of_nonneg ha]
        exact add_le_add ((mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le ha).trans_eq (mul_one a)) hE0
  have hfac : ‖euclideanOperator (1-(a • (1:Matrix n n ℝ)+E)*W⁻¹)‖ ≤ 2 := by
    rw [euclidean_operator_sub, euclidean_operator_one, euclidean_operator_mul]
    calc
      _ ≤ ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)‖ +
          ‖(euclideanOperator (a • (1:Matrix n n ℝ)+E)).comp (euclideanOperator W⁻¹)‖ := norm_sub_le _ _
      _ ≤ 1+(a+H)*(1/(L+a)) := by
        apply add_le_add ContinuousLinearMap.norm_id_le
        exact ((euclideanOperator (a • (1:Matrix n n ℝ)+E)).opNorm_comp_le (euclideanOperator W⁻¹)).trans
          (mul_le_mul hU hi (norm_nonneg _) (by linarith))
      _ ≤ 2 := by
        have hh : (a+H)/(L+a) ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hh1 : (a+H)*(1/(L+a)) ≤ 1 := by
          simpa only [div_eq_mul_inv, one_mul] using hh
        linarith
  have htail : ‖euclideanOperator ((Z+D)*W⁻¹)‖ ≤ K₀+1/2 := by
    rw [euclidean_operator_mul]
    calc
      _ ≤ ‖euclideanOperator (Z+D)‖ * ‖euclideanOperator W⁻¹‖ := (euclideanOperator (Z+D)).opNorm_comp_le (euclideanOperator W⁻¹)
      _ ≤ (K₀*L+H)*(1/(L+a)) := by
        apply mul_le_mul _ hi (norm_nonneg _) (by positivity)
        rw [euclidean_operator_add]
        exact (norm_add_le _ _).trans (add_le_add hZ hD0)
      _ ≤ K₀+1/2 := by
        have hh : (K₀*L+H)/(L+a) ≤ K₀+1/2 := (div_le_iff₀ hden).mpr (by
          nlinarith [mul_nonneg hK₀ ha])
        simpa only [div_eq_mul_inv, mul_one, one_mul] using hh
  have hmain : ‖euclideanOperator (C₀*W₀⁻¹*(1-(a • (1:Matrix n n ℝ)+E)*W⁻¹))‖ ≤ K*2 := by
    apply le_trans (euclidean_operator_norm_mul_le (C₀*W₀⁻¹) (1-(a • (1:Matrix n n ℝ)+E)*W⁻¹))
    exact mul_le_mul hC hfac
      (norm_nonneg (euclideanOperator (1-(a • (1:Matrix n n ℝ)+E)*W⁻¹))) hK
  have hadd : ‖euclideanOperator ((C₀+Z+D)*W⁻¹)‖ ≤
      ‖euclideanOperator (C₀*W₀⁻¹*(1-(a • (1:Matrix n n ℝ)+E)*W⁻¹))‖ +
      ‖euclideanOperator ((Z+D)*W⁻¹)‖ := by
    rw [perturbed_regression_identity W W₀ E C₀ Z D a hW hW₀ hdef, euclidean_operator_add]
    exact norm_add_le _ _
  linarith

end GramCov
