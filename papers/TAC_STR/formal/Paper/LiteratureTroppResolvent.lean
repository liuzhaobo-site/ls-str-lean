import Paper.TroppApplication
import Paper.ConditionalTrace

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace GramCov.LiteratureTropp
open Matrix RLS MeasureTheory Filter
open scoped GramCov MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology

theorem inverse_order {d : ℕ} (A B : Mat d)
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  apply Matrix.le_iff.mpr
  refine ⟨hA.inv.isHermitian.sub hB.inv.isHermitian, fun x => ?_⟩
  let u := A⁻¹ *ᵥ x
  let v := B⁻¹ *ᵥ x
  have hu : A*ᵥu=x := by
    change A*ᵥ(A⁻¹*ᵥx)=x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), Matrix.one_mulVec]
  have hv : B*ᵥv=x := by
    change B*ᵥ(B⁻¹*ᵥx)=x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), Matrix.one_mulVec]
  have hp := hA.posSemidef.2 (u-v)
  have hab := (Matrix.le_iff.mp hAB).2 v
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hu, hv] at hab
  simp only [star_trivial, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hu] at hp
  rw [hermitian_pairing A hA.isHermitian u v, hu] at hp
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  change 0 ≤ x ⬝ᵥ u-x ⬝ᵥ v
  rw [dotProduct_comm x u, dotProduct_comm x v]
  linarith

theorem inverse_of_scalar_lower {d : ℕ} (A : Mat d) (r : ℝ)
    (hr : 0 < r) (hA : r • (1 : Mat d) ≤ A) :
    A⁻¹ ≤ r⁻¹ • (1 : Mat d) := by
  have hI : (r • (1 : Mat d)).PosDef := Matrix.PosDef.one.smul hr
  have hp := matrix_positive_of_scalar_lower A r hr hA
  have hi := inverse_order _ _ hI hp hA
  have he : (r • (1 : Mat d))⁻¹ = r⁻¹ • (1 : Mat d) := by
    apply Matrix.inv_eq_right_inv
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]
  rwa [he] at hi

theorem resolvent_identity {d : ℕ} (B D : Mat d)
    (hB : B.PosDef) (hBD : (B-D).PosDef) :
    (B-D)⁻¹ = B⁻¹+B⁻¹*D*B⁻¹+B⁻¹*D*(B-D)⁻¹*D*B⁻¹ := by
  have hBP : B*B⁻¹=1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  have hPB : B⁻¹*B=1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  have hCQ : (B-D)*(B-D)⁻¹=1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hBD.det_pos.ne')
  have hQC : (B-D)⁻¹*(B-D)=1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hBD.det_pos.ne')
  have hleft : (B-D)⁻¹=B⁻¹+B⁻¹*D*(B-D)⁻¹ := by
    have he := congrArg (fun T : Mat d => B⁻¹*T) hCQ
    dsimp only at he
    rw [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc, hPB,
      Matrix.one_mul, Matrix.mul_one] at he
    simpa only [Matrix.mul_assoc] using sub_eq_iff_eq_add.mp he
  have hright : (B-D)⁻¹=B⁻¹+(B-D)⁻¹*D*B⁻¹ := by
    have he := congrArg (fun T : Mat d => T*B⁻¹) hQC
    dsimp only at he
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ B B⁻¹, hBP,
      Matrix.mul_one, Matrix.one_mul] at he
    simpa only [Matrix.mul_assoc] using sub_eq_iff_eq_add.mp he
  calc
    (B-D)⁻¹ = B⁻¹+B⁻¹*D*(B⁻¹+(B-D)⁻¹*D*B⁻¹) := by
      calc
        _ = B⁻¹+B⁻¹*D*(B-D)⁻¹ := hleft
        _ = _ := by rw [← hright]
    _ = _ := by noncomm_ring

theorem resolvent_order_bound {d : ℕ} (B D : Mat d) (κ : ℝ)
    (hB : B.PosDef) (hD : D.IsHermitian) (hBD : (B-D).PosDef)
    (hκ : (B-D)⁻¹ ≤ κ • (1 : Mat d)) :
    (B-D)⁻¹ ≤ B⁻¹+B⁻¹*D*B⁻¹+κ • (B⁻¹*(D*D)*B⁻¹) := by
  have hs : (B⁻¹)ᴴ=B⁻¹ := hB.inv.isHermitian
  have hD' : Dᴴ=D := hD
  have hh := (Matrix.le_iff.mp hκ).conjTranspose_mul_mul_same (D*B⁻¹)
  have hi : B⁻¹*D*(B-D)⁻¹*D*B⁻¹ ≤ κ • (B⁻¹*(D*D)*B⁻¹) := by
    apply Matrix.le_iff.mpr
    convert hh using 1 <;>
      simp only [Matrix.conjTranspose_mul, hs, hD', Matrix.mul_sub, Matrix.sub_mul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  rw [resolvent_identity B D hB hBD]
  exact add_le_add_left hi _

end GramCov.LiteratureTropp
