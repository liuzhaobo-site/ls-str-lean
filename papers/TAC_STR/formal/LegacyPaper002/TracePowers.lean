import LegacyPaper002.InverseMaximal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment

noncomputable def spectralPower {d : ℕ} (A : Mat d) (p : ℝ) : Mat d := cfc (fun x : ℝ => x^p) A

theorem spectral_power_representation {d : ℕ} (A : Mat d) (hA : A.IsHermitian) (p : ℝ) :
    spectralPower A p = (hA.eigenvectorUnitary : Mat d)*Matrix.diagonal (fun i => (hA.eigenvalues i)^p)*
      (hA.eigenvectorUnitary : Mat d)ᵀ := by
  rw [spectralPower,hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]

theorem eigenframe_orthogonal {d : ℕ} (A : Mat d) (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Mat d)ᵀ*(hA.eigenvectorUnitary : Mat d)=1 := by
  simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
    unitary.coe_star_mul_self hA.eigenvectorUnitary

theorem trace_orthogonal {d : ℕ} (Q A : Mat d) (hQ : Qᵀ*Q=1) : Matrix.trace (Q*A*Qᵀ)=Matrix.trace A := by
  rw [Matrix.trace_mul_cycle,hQ,one_mul]

theorem trace_spectral_power {d : ℕ} (A : Mat d) (hA : A.IsHermitian) (p : ℝ) :
    Matrix.trace (spectralPower A p)=∑ i, (hA.eigenvalues i)^p := by
  rw [spectral_power_representation A hA p,trace_orthogonal _ _ (eigenframe_orthogonal A hA),Matrix.trace_diagonal]

theorem spectral_power_one {d : ℕ} (A : Mat d) (hA : A.IsHermitian) : spectralPower A 1=A := by
  simp only [spectralPower,Real.rpow_one]
  exact cfc_id ℝ A

theorem trace_mixed_diagonal {d : ℕ} (Q A : Mat d) (v : Fin d → ℝ) :
    Matrix.trace ((Q*Matrix.diagonal v*Qᵀ)*A)=∑ i, v i*(Qᵀ*A*Q) i i := by
  calc
    _ = Matrix.trace (Q*(Matrix.diagonal v*(Qᵀ*A))) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Matrix.diagonal v*(Qᵀ*A))*Q) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Matrix.diagonal v*(Qᵀ*A*Q)) := by simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul]

theorem scalar_power_tangent (x y β : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hb : 0 ≤ β) (hb1 : β ≤ 1) :
    y^β ≤ x^β+β*x^(β-1)*(y-x) := by
  have h := rpow_one_add_le_one_add_mul_self (s := y/x-1) (p := β)
    (by have := div_nonneg hy hx.le;linarith) hb hb1
  rw [add_sub_cancel,Real.div_rpow hy hx.le] at h
  have hh := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le β)
  have hp : x^β ≠ 0 := (Real.rpow_pos_of_pos hx β).ne'
  rw [mul_div_cancel₀ _ hp] at hh
  rw [Real.rpow_sub_one hx.ne' β]
  convert hh using 1 <;> field_simp <;> ring

theorem orthogonal_row_squares {d : ℕ} (Q : Mat d) (hQ : Qᵀ*Q=1) (i : Fin d) :
    ∑ j, (Q i j)^2=1 := by
  have h := congrFun (congrFun (orthogonal_reverse Q hQ) i) i
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,pow_two] using h

theorem orthogonal_col_squares {d : ℕ} (Q : Mat d) (hQ : Qᵀ*Q=1) (j : Fin d) :
    ∑ i, (Q i j)^2=1 := by
  have h := congrFun (congrFun hQ j) j
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,pow_two] using h

theorem orthogonal_product {d : ℕ} (U V : Mat d) (hU : Uᵀ*U=1) (hV : Vᵀ*V=1) :
    (Uᵀ*V)ᵀ*(Uᵀ*V)=1 := by
  rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  calc
    _ = Vᵀ*(U*Uᵀ)*V := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [orthogonal_reverse U hU,Matrix.mul_one,hV]

theorem conjugated_diagonal_entry {d : ℕ} (V : Mat d) (q : Fin d → ℝ) (i : Fin d) :
    (V*Matrix.diagonal q*Vᵀ) i i=∑ j, (V i j)^2*q j := by
  change (∑ j, (V*Matrix.diagonal q) i j*V i j)=_
  simp only [Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem spectral_mixed_trace {d : ℕ} (P Q : Mat d) (hP : P.IsHermitian)
    (hQ : Q.IsHermitian) (p : ℝ) :
    Matrix.trace (spectralPower P p*Q)=∑ i, ∑ j,
      (hP.eigenvalues i)^p*((((hP.eigenvectorUnitary : Mat d)ᵀ*(hQ.eigenvectorUnitary : Mat d)) i j)^2*hQ.eigenvalues j) := by
  let U := (hP.eigenvectorUnitary : Mat d)
  let V := (hQ.eigenvectorUnitary : Mat d)
  have he : Uᵀ*Q*U=(Uᵀ*V)*Matrix.diagonal hQ.eigenvalues*(Uᵀ*V)ᵀ := by
    conv_lhs => rw [hQ.spectral_theorem]
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq,Matrix.mul_assoc,U,V]
  rw [spectral_power_representation P hP p,trace_mixed_diagonal,he]
  apply Finset.sum_congr rfl
  intro i hi
  rw [conjugated_diagonal_entry,Finset.mul_sum]

theorem trace_power_tangent {d : ℕ} (P Q : Mat d) (hP : P.PosDef) (hQ : Q.PosDef)
    (β : ℝ) (hb : 0 ≤ β) (hb1 : β ≤ 1) :
    Matrix.trace (spectralPower Q β) ≤ Matrix.trace (spectralPower P β)+
      β*(Matrix.trace (spectralPower P (β-1)*Q)-Matrix.trace (spectralPower P β)) := by
  let V := (hP.1.eigenvectorUnitary : Mat d)ᵀ*(hQ.1.eigenvectorUnitary : Mat d)
  have hV := orthogonal_product _ _ (eigenframe_orthogonal P hP.1) (eigenframe_orthogonal Q hQ.1)
  have hs := Finset.sum_le_sum (fun (i : Fin d) (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun (j : Fin d) (_ : j ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (scalar_power_tangent (hP.1.eigenvalues i) (hQ.1.eigenvalues j)
        β (hP.eigenvalues_pos i) (hQ.eigenvalues_pos j).le hb hb1) (sq_nonneg (V i j))))
  have hleft : (∑ i, ∑ j, (V i j)^2*(hQ.1.eigenvalues j)^β)=∑ j, (hQ.1.eigenvalues j)^β := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_mul,orthogonal_col_squares V hV,one_mul]
  have hright : (∑ i, ∑ j, (V i j)^2*((hP.1.eigenvalues i)^β+
      β*(hP.1.eigenvalues i)^(β-1)*(hQ.1.eigenvalues j-hP.1.eigenvalues i))) =
      (∑ i, (hP.1.eigenvalues i)^β)+β*((∑ i, ∑ j,
      (hP.1.eigenvalues i)^(β-1)*((V i j)^2*hQ.1.eigenvalues j))-(∑ i, (hP.1.eigenvalues i)^β)) := by
    have he (i : Fin d) : (∑ j, (V i j)^2*((hP.1.eigenvalues i)^β+
        β*(hP.1.eigenvalues i)^(β-1)*(hQ.1.eigenvalues j-hP.1.eigenvalues i))) =
        (hP.1.eigenvalues i)^β+β*((∑ j, (hP.1.eigenvalues i)^(β-1)*((V i j)^2*hQ.1.eigenvalues j))-(hP.1.eigenvalues i)^β) := by
      have hp : (hP.1.eigenvalues i)^(β-1)*hP.1.eigenvalues i=(hP.1.eigenvalues i)^β := by
        rw [← Real.rpow_add_one (hP.eigenvalues_pos i).ne',sub_add_cancel]
      calc
        _ = (∑ j, (V i j)^2)*((hP.1.eigenvalues i)^β-β*((hP.1.eigenvalues i)^(β-1)*hP.1.eigenvalues i))+
            β*(∑ j, (hP.1.eigenvalues i)^(β-1)*((V i j)^2*hQ.1.eigenvalues j)) := by
          simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = _ := by rw [orthogonal_row_squares V hV,hp];ring
    simp_rw [he]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
  rw [hleft,hright] at hs
  simpa only [trace_spectral_power _ hQ.1,trace_spectral_power _ hP.1,spectral_mixed_trace P Q hP.1 hQ.1,V] using hs

end Paper002.Moment
