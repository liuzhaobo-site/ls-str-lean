import Paper.SourceComparisonEvent
set_option autoImplicit false
open Matrix
open GramCov.RLS
open scoped BigOperators MatrixOrder
namespace GramCov.Nonexit

theorem positive_quadratic_domination_order {d : ℕ} (A B : Mat d)
    (hA : A.PosSemidef) (hB : B.IsHermitian) (c : ℝ) (hc : 0≤c)
    (hquad : ∀x : Vec d,c*(x ⬝ᵥ(A*ᵥx))≤x ⬝ᵥ(B*ᵥx)) : c • A≤B := by
  apply Matrix.le_iff.mpr
  refine ⟨hB.sub (hA.smul hc).isHermitian,?_⟩
  intro x
  have hx : star x=x:=by ext i;simp
  rw [hx]
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  exact sub_nonneg.mpr (hquad x)

theorem positive_quadratic_comparison_order {d : ℕ} (B M : Mat d)
    (hB : B.PosSemidef) (hM : M.PosSemidef) (c C : ℝ) (hc : 0≤c) (hC : 0≤C)
    (hquad : ∀x : Vec d,c*(x ⬝ᵥ(B*ᵥx))≤x ⬝ᵥ(M*ᵥx) ∧ x ⬝ᵥ(M*ᵥx)≤C*(x ⬝ᵥ(B*ᵥx))) :
    c • B≤M ∧ M≤C • B := by
  refine ⟨positive_quadratic_domination_order B M hB hM.isHermitian c hc (fun x=>(hquad x).1),?_⟩
  have hh:=positive_quadratic_domination_order M (C • B) hM (hB.smul hC).isHermitian 1 zero_le_one (fun x=>by
    simpa only [one_mul,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] using (hquad x).2)
  simpa only [one_smul] using hh

end GramCov.Nonexit
