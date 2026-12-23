import Paper.LocalInformation
import Paper.RLSDeterminant

set_option autoImplicit false
namespace Paper002.LiteratureGuo
open Matrix Real
open scoped BigOperators MatrixOrder

-- Source: latex/main.tex:257-260, regularized logarithmic LS bound.
-- This deterministic intermediate step also covers the zero regressor.
theorem identity_information_log_bound {d : ℕ} (φ : ℕ → Paper002.Vec d) (n : ℕ) :
    Real.log ((Paper002.information (1 : Paper002.Mat d) φ n).det) ≤
      (d : ℝ) * Real.log (Paper002.regressorEnergy φ n) := by
  have hsum : 0 ≤ ∑ j ∈ Finset.range n, Paper002.coordinateSquare (φ j) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg (φ j i)
  simpa only [Matrix.det_one, div_one, Paper002.regressorEnergy] using
    GramCov.LocalEnergy.information_log_energy_bound (1 : Paper002.Mat d)
      Matrix.PosDef.one φ n 1 (∑ j ∈ Finset.range n, Paper002.coordinateSquare (φ j))
      zero_lt_one hsum (by simp) le_rfl

theorem identity_leverage_log_bound {d : ℕ} (φ : ℕ → Paper002.Vec d) (n : ℕ) :
    (∑ j ∈ Finset.range n,
      Paper002.leverage (Paper002.information (1 : Paper002.Mat d) φ j) (φ j) /
        (1 + Paper002.leverage (Paper002.information (1 : Paper002.Mat d) φ j) (φ j))) ≤
      (d : ℝ) * Real.log (Paper002.regressorEnergy φ n) := by
  have h := GramCov.RLS.leverage_sum_log_determinant (1 : Paper002.Mat d) φ
    Matrix.PosDef.one n
  simp only [Matrix.det_one, div_one] at h
  exact h.trans (identity_information_log_bound φ n)

end Paper002.LiteratureGuo
