import Paper.BoundedMatrix

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace GramCov.LiteratureTropp
open Matrix RLS MeasureTheory Filter
open scoped GramCov MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology

theorem normalized_square_le {d : ℕ} (Z : Mat d) (h0 : 0 ≤ Z) (h1 : Z ≤ 1) :
    Z*Z ≤ Z := by
  have hZ := h0.posSemidef.isHermitian
  let U : Mat d := hZ.eigenvectorUnitary
  have hdiag : (Matrix.diagonal (fun i => hZ.eigenvalues i-hZ.eigenvalues i*hZ.eigenvalues i)).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    have hx := normalized_matrix_spectrum Z h0 h1 (hZ.eigenvalues_mem_spectrum_real i)
    nlinarith
  have hp := hdiag.mul_mul_conjTranspose_same U
  apply Matrix.le_iff.mpr
  convert hp using 1
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hz : Z=U*Matrix.diagonal hZ.eigenvalues*Uᵀ := gram_spectral Z hZ
  have hu : Uᵀ*U=1 := gram_frame_orthogonal Z hZ
  calc
    Z-Z*Z = U*Matrix.diagonal hZ.eigenvalues*Uᵀ-
      U*Matrix.diagonal (fun i => hZ.eigenvalues i*hZ.eigenvalues i)*Uᵀ := by
      apply congrArg₂ (·-·) hz
      calc
        Z*Z = (U*Matrix.diagonal hZ.eigenvalues*Uᵀ)*(U*Matrix.diagonal hZ.eigenvalues*Uᵀ) := congrArg₂ (·*·) hz hz
        _ = _ := frame_product U hu _ _
    _ = _ := by simp only [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]

theorem square_sub_le {d : ℕ} (A B : Mat d)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A-B)*(A-B) ≤ (2 : ℝ) • (A*A+B*B) := by
  have h := (IsSelfAdjoint.add hA hB).sq_nonneg
  apply Matrix.le_iff.mpr
  convert h.posSemidef using 1
  simp only [sq, two_smul]
  noncomm_ring

theorem normalized_drift_square_bound {d : ℕ} (M Z : Mat d)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1) (c : ℝ) :
    (c • M-Z)*(c • M-Z) ≤ (2*c^2) • M+(2 : ℝ) • Z := by
  have h := square_sub_le (c • M) Z
    (IsSelfAdjoint.smul (IsSelfAdjoint.all c) hM0.posSemidef.isHermitian)
    hZ0.posSemidef.isHermitian
  have hM := matrix_smul_mono _ _ (c^2) (sq_nonneg c) (normalized_square_le M hM0 hM1)
  have hsum := add_le_add hM (normalized_square_le Z hZ0 hZ1)
  have htwo := matrix_smul_mono _ _ 2 (by norm_num) hsum
  apply h.trans
  convert htwo using 1 <;>
    simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, sq, mul_assoc]

end GramCov.LiteratureTropp
