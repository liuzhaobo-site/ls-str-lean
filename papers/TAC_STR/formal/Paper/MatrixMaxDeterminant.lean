import Paper.MatrixMaxBudget
import Paper.OuterApplication

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory Filter
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology ENNReal

-- Ordered eigenvalues are unnecessary: every eigenvalue is tested directly.
theorem matrixmax_eigenvalues_above_one {d : ℕ} (Q : Mat d) (hQ : Q.IsHermitian)
    (hIQ : (1:Mat d)≤Q) (i : Fin d) : 1≤hQ.eigenvalues i := by
  let u : EuclideanSpace ℝ (Fin d) := hQ.eigenvectorBasis i
  have hn : ‖u‖=1 := hQ.eigenvectorBasis.orthonormal.1 i
  have he : (⇑u : Vec d) ⬝ᵥ (⇑u : Vec d)=1 := by
    have hh := euclidean_inner_action (1:Mat d) (⇑u : Vec d)
    rw [euclidean_operator_one,ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq,
      Matrix.one_mulVec] at hh
    have hp : WithLp.toLp 2 (⇑u : Vec d)=u := by ext j;rfl
    rw [hp,hn] at hh
    simpa using hh.symm
  have hh := (Matrix.le_iff.mp hIQ).2 (⇑u : Vec d)
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,he] at hh
  have hvalue : hQ.eigenvalues i=(⇑u : Vec d) ⬝ᵥ (Q *ᵥ (⇑u : Vec d)) := by
    simpa only [u,star_trivial,RCLike.re_to_real] using hQ.eigenvalues_eq i
  rw [hvalue]
  linarith

theorem matrixmax_eigenvalue_below_det {d : ℕ} (Q : Mat d) (hQ : Q.IsHermitian)
    (hIQ : (1:Mat d)≤Q) (i : Fin d) : hQ.eigenvalues i≤Q.det := by
  classical
  have h1 (j : Fin d) := matrixmax_eigenvalues_above_one Q hQ hIQ j
  have hprod : 1≤∏ j ∈ Finset.univ.erase i,hQ.eigenvalues j := by
    simpa using Finset.prod_le_prod (fun j (hj : j∈Finset.univ.erase i) => (zero_le_one: (0:ℝ)≤1))
      (fun j (hj : j∈Finset.univ.erase i) => h1 j)
  have hmul := mul_le_mul_of_nonneg_right hprod (le_trans zero_le_one (h1 i))
  rw [one_mul] at hmul
  rw [hQ.det_eq_prod_eigenvalues]
  simpa only [RCLike.ofReal_real_eq_id,Function.comp_def,Finset.prod_erase_mul _ _ (Finset.mem_univ i)] using hmul

theorem matrixmax_one_le_det_bound {d : ℕ} (Q : Mat d) (hQ : Q.IsHermitian)
    (hIQ : (1:Mat d)≤Q) : Q≤Q.det • (1:Mat d) := by
  let U : Mat d := hQ.eigenvectorUnitary
  have hdiag : (Matrix.diagonal (fun i => Q.det-hQ.eigenvalues i)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (matrixmax_eigenvalue_below_det Q hQ hIQ i))
  have hconj := hdiag.mul_mul_conjTranspose_same U
  have hU : U*Uᴴ=(1:Mat d) := by
    exact unitary.coe_mul_star_self hQ.eigenvectorUnitary
  have hspec : U*Matrix.diagonal (hQ.eigenvalues)*Uᴴ=Q := by
    simpa only [U,RCLike.ofReal_real_eq_id,Function.id_comp] using hQ.spectral_theorem.symm
  have hdiagEq : Matrix.diagonal (fun i => Q.det-hQ.eigenvalues i)=
      Q.det • (1:Mat d)-Matrix.diagonal hQ.eigenvalues := by
    ext i j
    by_cases h : i=j
    · subst j;simp
    · simp [h]
  apply Matrix.le_iff.mpr
  convert hconj using 1
  rw [hdiagEq,Matrix.mul_sub,Matrix.sub_mul,hspec,Matrix.mul_smul,mul_one,Matrix.smul_mul,hU]

theorem matrixmax_whitened_det {d : ℕ} (A B : Mat d) (hA : A.PosDef) :
    (Paper002.Moment.inverseSqrt A*B*Paper002.Moment.inverseSqrt A).det=B.det/A.det := by
  let C : Mat d := Paper002.Moment.inverseSqrt A
  have hdetC : C.det*C.det=A.det⁻¹ := by
    rw [← Matrix.det_mul,Paper002.Moment.inverse_sqrt_square A hA,Matrix.det_nonsing_inv]
    exact Ring.inverse_eq_inv A.det
  change (C*B*C).det=_
  rw [Matrix.det_mul,Matrix.det_mul]
  calc
    _ = (C.det*C.det)*B.det := by ring
    _ = _ := by rw [hdetC];ring

theorem matrixmax_relative_det_comparison {d : ℕ} (A B : Mat d)
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A≤B) (R : ℝ)
    (hR : B.det≤R*A.det) : B≤R • A := by
  let C : Mat d := Paper002.Moment.inverseSqrt A
  let Q : Mat d := C*B*C
  have hC : C.PosDef := Paper002.Moment.inverse_sqrt_positive A hA
  have hs : Cᵀ=C := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian
  have hsi : (C⁻¹)ᵀ=C⁻¹ := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.inv.isHermitian
  have hwhite : C*A*C=(1:Mat d) := Paper002.Moment.matrix_whitening A hA
  have hIQ : (1:Mat d)≤Q := by
    simpa only [hs,hwhite,Q] using matrix_conjugate_mono C A B hAB
  have hQ : Q.IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,hs,Q] using
      Matrix.isHermitian_mul_mul_conjTranspose C hB.isHermitian
  have hdetQ : Q.det=B.det/A.det := by
    exact matrixmax_whitened_det A B hA
  have hdetR : Q.det≤R := by
    rw [hdetQ]
    exact (div_le_iff₀ hA.det_pos).mpr (by simpa only [mul_comm] using hR)
  have hbound := matrixmax_one_le_det_bound Q hQ hIQ
  have hCl : C⁻¹*C=(1:Mat d) := Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
  have hCr : C*C⁻¹=(1:Mat d) := Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
  have hback : C⁻¹*Q*C⁻¹=B := by
    calc
      _ = (C⁻¹*C)*B*(C*C⁻¹) := by dsimp only [Q];noncomm_ring
      _ = B := by rw [hCl,hCr,one_mul,mul_one]
  have hbackOne : C⁻¹*(1:Mat d)*C⁻¹=A := by
    calc
      _ = C⁻¹*(C*A*C)*C⁻¹ := by rw [hwhite]
      _ = (C⁻¹*C)*A*(C*C⁻¹) := by noncomm_ring
      _ = A := by rw [hCl,hCr,one_mul,mul_one]
  have hconj := matrix_conjugate_mono C⁻¹ Q (Q.det • (1:Mat d)) hbound
  rw [hsi,hback,Matrix.mul_smul,Matrix.smul_mul,hbackOne] at hconj
  apply hconj.trans
  exact Matrix.le_iff.mpr (by
    have h := hA.posSemidef.smul (sub_nonneg.mpr hdetR)
    simpa only [sub_smul] using h)

theorem matrixmax_eigenvalues_below_scalar {d : ℕ} (Q : Mat d) (hQ : Q.IsHermitian)
    (a : ℝ) (hQa : Q≤a • (1:Mat d)) (i : Fin d) : hQ.eigenvalues i≤a := by
  let u : EuclideanSpace ℝ (Fin d) := hQ.eigenvectorBasis i
  have hn : ‖u‖=1 := hQ.eigenvectorBasis.orthonormal.1 i
  have he : (⇑u : Vec d) ⬝ᵥ (⇑u : Vec d)=1 := by
    have hh := euclidean_inner_action (1:Mat d) (⇑u : Vec d)
    rw [euclidean_operator_one,ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq,
      Matrix.one_mulVec] at hh
    have hp : WithLp.toLp 2 (⇑u : Vec d)=u := by ext j;rfl
    rw [hp,hn] at hh
    simpa using hh.symm
  have hh := (Matrix.le_iff.mp hQa).2 (⇑u : Vec d)
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,he,mul_one] at hh
  have hvalue : hQ.eigenvalues i=(⇑u : Vec d) ⬝ᵥ (Q *ᵥ (⇑u : Vec d)) := by
    simpa only [u,star_trivial,RCLike.re_to_real] using hQ.eigenvalues_eq i
  rw [hvalue]
  linarith

theorem matrixmax_det_relative_upper {d : ℕ} (A B : Mat d)
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A≤B) (a : ℝ)
    (hBa : B≤a • A) : B.det≤a^d*A.det := by
  let C : Mat d := Paper002.Moment.inverseSqrt A
  let Q : Mat d := C*B*C
  have hC : C.PosDef := Paper002.Moment.inverse_sqrt_positive A hA
  have hs : Cᵀ=C := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian
  have hwhite : C*A*C=(1:Mat d) := Paper002.Moment.matrix_whitening A hA
  have hIQ : (1:Mat d)≤Q := by
    simpa only [hs,hwhite,Q] using matrix_conjugate_mono C A B hAB
  have hQa : Q≤a • (1:Mat d) := by
    simpa only [hs,Q,Matrix.mul_smul,Matrix.smul_mul,hwhite] using matrix_conjugate_mono C B (a • A) hBa
  have hQ : Q.IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,hs,Q] using
      Matrix.isHermitian_mul_mul_conjTranspose C hB.isHermitian
  have hprod : (∏ i : Fin d,hQ.eigenvalues i)≤a^d := by
    have h := Finset.prod_le_prod (fun i (_ : i∈(Finset.univ : Finset (Fin d))) =>
      zero_le_one.trans (matrixmax_eigenvalues_above_one Q hQ hIQ i))
      (fun i (_ : i∈(Finset.univ : Finset (Fin d))) => matrixmax_eigenvalues_below_scalar Q hQ a hQa i)
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h
  have hdetQ : Q.det≤a^d := by
    simpa only [hQ.det_eq_prod_eigenvalues,RCLike.ofReal_real_eq_id] using hprod
  have he := matrixmax_whitened_det A B hA
  change Q.det=_ at he
  rw [he] at hdetQ
  exact (div_le_iff₀ hA.det_pos).mp hdetQ

theorem matrixmax_det_mono {d : ℕ} (A B : Mat d)
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A≤B) : A.det≤B.det := by
  let C : Mat d := Paper002.Moment.inverseSqrt A
  let Q : Mat d := C*B*C
  have hC : C.PosDef := Paper002.Moment.inverse_sqrt_positive A hA
  have hs : Cᵀ=C := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian
  have hwhite : C*A*C=(1:Mat d) := Paper002.Moment.matrix_whitening A hA
  have hIQ : (1:Mat d)≤Q := by
    simpa only [hs,hwhite,Q] using matrix_conjugate_mono C A B hAB
  have hQ : Q.IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,hs,Q] using
      Matrix.isHermitian_mul_mul_conjTranspose C hB.isHermitian
  have hprod : 1≤∏ i : Fin d,hQ.eigenvalues i := by
    simpa using Finset.prod_le_prod (fun i (_ : i∈(Finset.univ : Finset (Fin d))) => (zero_le_one:(0:ℝ)≤1))
      (fun i (_ : i∈(Finset.univ : Finset (Fin d))) => matrixmax_eigenvalues_above_one Q hQ hIQ i)
  have hdetQ : 1≤Q.det := by
    simpa only [hQ.det_eq_prod_eigenvalues,RCLike.ofReal_real_eq_id] using hprod
  have he := matrixmax_whitened_det A B hA
  change Q.det=_ at he
  rw [he] at hdetQ
  simpa only [one_mul] using (le_div_iff₀ hA.det_pos).mp hdetQ

theorem matrixmax_additive_growth_relative {d : ℕ} (A B : Mat d) (L C t : ℝ)
    (hL : 0<L) (hC : 0≤C) (ht : 0≤t) (hAL : L • (1:Mat d)≤A)
    (hupper : B≤A+(C*t) • (1:Mat d)) : B≤(1+C*t/L) • A := by
  have hscale : (C*t) • (1:Mat d)≤(C*t/L) • A := by
    have h := (Matrix.le_iff.mp hAL).smul (show 0≤C*t/L by positivity)
    have he : (C*t/L)*L=C*t := by field_simp
    simpa only [smul_sub,smul_smul,he] using h
  have h := hupper.trans (add_le_add_left hscale A)
  simpa only [add_smul,one_smul] using h

theorem matrixmax_det_growth_bound {d : ℕ} (A B : Mat d)
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A≤B) (L C t : ℝ)
    (hL : 0<L) (hC : 0≤C) (ht : 0≤t) (hAL : L • (1:Mat d)≤A)
    (hupper : B≤A+(C*t) • (1:Mat d)) : B.det/A.det≤(1+C*t/L)^d := by
  have hrel := matrixmax_additive_growth_relative A B L C t hL hC ht hAL hupper
  exact (div_le_iff₀ hA.det_pos).mpr (matrixmax_det_relative_upper A B hA hB hAB _ hrel)

end GramCov
