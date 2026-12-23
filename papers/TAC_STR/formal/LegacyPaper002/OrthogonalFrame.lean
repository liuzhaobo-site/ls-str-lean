import LegacyPaper002.CrossBlock

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment

/-- An explicit reflection; its zero vector case is the identity by total real division. -/
noncomputable def householder {d : ℕ} (v : Vec d) : Mat d :=
  1 - (2/(v ⬝ᵥ v)) • vecMulVec v v

theorem householder_transpose {d : ℕ} (v : Vec d) : (householder v)ᵀ = householder v := by
  simp only [householder,transpose_sub,transpose_one,transpose_smul,transpose_vecMulVec]

theorem householder_square {d : ℕ} (v : Vec d) : householder v * householder v = 1 := by
  by_cases hv : v = 0
  · simp [householder,hv]
  · have hq : v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_self_eq_zero.mp h)
    simp only [householder,sub_mul,mul_sub,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,
      vecMulVec_mul_vecMulVec,vecMulVec_smul,smul_smul]
    ext i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    field_simp
    <;> ring

theorem householder_orthogonal {d : ℕ} (v : Vec d) : (householder v)ᵀ * householder v = 1 := by
  rw [householder_transpose,householder_square]

theorem householder_action {d : ℕ} (v x : Vec d) :
    householder v *ᵥ x = x - ((2/(v ⬝ᵥ v))*(v ⬝ᵥ x)) • v := by
  simp only [householder,sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec,smul_smul]
  ext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op]
  ring

theorem householder_unit_direction {d : ℕ} (j : Fin d) (h : Vec d) (hh : h ⬝ᵥ h = 1) :
    householder (Pi.single j 1-h) *ᵥ Pi.single j 1 = h := by
  let e : Vec d := Pi.single j 1
  let v := e-h
  by_cases hv : v = 0
  · have heh : e = h := sub_eq_zero.mp hv
    simp only [show Pi.single j 1-h=v from rfl,hv,householder,zero_dotProduct,div_zero,zero_smul,sub_zero,one_mulVec]
    exact heh
  · have hq : v ⬝ᵥ v ≠ 0 := fun hv0 => hv (dotProduct_self_eq_zero.mp hv0)
    have hee : e ⬝ᵥ e = 1 := by simp [e]
    have hhe : h ⬝ᵥ e = h j := by simp [e]
    have heh : e ⬝ᵥ h = h j := by simp [e]
    have hve : v ⬝ᵥ e = 1-h j := by simp only [v,sub_dotProduct,hee,hhe]
    have hvv : v ⬝ᵥ v = 2*(1-h j) := by
      simp only [v,sub_dotProduct,dotProduct_sub,hee,hhe,heh,hh]
      ring
    have hf : (2/(v ⬝ᵥ v))*(v ⬝ᵥ e) = 1 := by
      rw [hve]
      field_simp
      linarith [hvv]
    change householder v *ᵥ e = h
    rw [householder_action,hf,one_smul]
    exact sub_sub_cancel e h

theorem householder_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (v : Ω → Vec d) (hv : Measurable v) : Measurable (fun ω => householder (v ω)) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact measurable_const.sub
    ((measurable_const.div (measurable_dot_product d v v hv hv)).mul
      (((measurable_pi_apply i).comp hv).mul ((measurable_pi_apply j).comp hv)))

end Paper002.Moment
