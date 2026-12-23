import TAC.Model
namespace TAC
open Paper002 Matrix
-- main.tex 85–91
theorem manuscriptUpdate {d : ℕ} (M : Mat d) (x v : Vec d) (y : ℝ) (h : M.PosDef) :
    update M x v y = x + (y - x ⬝ᵥ v) • ((M + vecMulVec v v)⁻¹ *ᵥ v) := by
  let N := informationNext M v
  have hn : N.PosDef := information_positive M v h
  have inj : Function.Injective (fun w : Vec d => N *ᵥ w) := by
    intro a b hab
    have e := congrArg (fun z : Vec d => N⁻¹ *ᵥ z) hab
    simpa only [mulVec_mulVec, Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.mpr hn.det_pos.ne'), one_mulVec] using e
  apply inj
  change informationNext M v *ᵥ update M x v y = N *ᵥ (x + (y - x ⬝ᵥ v) • (N⁻¹ *ᵥ v))
  rw [update_normal M x v y h, Matrix.mulVec_add, Matrix.mulVec_smul, inverse_action N v hn]
  simp only [N, informationNext, Matrix.add_mulVec, outer_action, dotProduct_comm x v]
  module
end TAC
