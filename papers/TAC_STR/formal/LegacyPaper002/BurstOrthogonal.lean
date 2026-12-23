import LegacyPaper002.BurstKernelPolynomial
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

theorem actual_kernel_orthogonal_decomposition (p q : ℕ) (truth : Vec (p+(q+1)))
    (Γ : Mat (p+(q+1))) (v : Vec (p+(q+1))) :
    let P := rangeProjection (actualImpulseGram p q truth Γ (p+(q+1)))
      (actual_impulse_gram_positive p q truth Γ (p+(q+1)))
    actualKernelNumerator p q truth (Γ*ᵥ(v-P*ᵥv))=0 ∧
      ∀ w : Vec (p+(q+1)),actualKernelNumerator p q truth (Γ*ᵥw)=0 → (P*ᵥv) ⬝ᵥw=0 := by
  let G := actualImpulseGram p q truth Γ (p+(q+1))
  let hG := actual_impulse_gram_positive p q truth Γ (p+(q+1))
  let P := rangeProjection G hG
  have hP : P*P=P := range_projection_idempotent G hG
  have hPs : Pᵀ=P := range_projection_symmetric G hG
  constructor
  · apply (actual_projection_kernel_iff_numerator_zero p q truth Γ (v-P*ᵥv)).mp
    change P*ᵥ(v-P*ᵥv)=0
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hP,sub_self]
  · intro w hw
    have hpw : P*ᵥw=0 := (actual_projection_kernel_iff_numerator_zero p q truth Γ w).mpr hw
    have hh := transpose_mulVec_dot P v w
    rw [hPs,hpw,dotProduct_zero] at hh
    exact hh

end Paper002.Moment.BurstWindow
