import Paper.BurstKernelInformation
import LegacyPaper002.BurstOrthogonal
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

-- Source: latex/main.tex:278-291,988. A finite basis of the actual kernel is
-- constructed, rather than assumed as an unexplained matrix interface.
theorem finite_submodule_basis_matrix (d : ℕ) (K : Submodule ℝ (Vec d)) :
    ∃ m : ℕ,∃ B : Matrix (Fin d) (Fin m) ℝ,
      Function.Injective (fun x : Vec m => B*ᵥx) ∧
      (∀ x : Vec m,B*ᵥx∈K) ∧
      ∀ v : Vec d,v∈K → ∃ x : Vec m,B*ᵥx=v := by
  classical
  let m := Module.finrank ℝ K
  let b := Module.finBasis ℝ K
  let f : Vec m →ₗ[ℝ] Vec d := K.subtype.comp b.equivFun.symm.toLinearMap
  let B : Matrix (Fin d) (Fin m) ℝ := LinearMap.toMatrix' f
  have he (x : Vec m) : B*ᵥx=(b.equivFun.symm x : K).val := by
    exact LinearMap.toMatrix'_mulVec f x
  refine ⟨m,B,?_,?_,?_⟩
  · intro x y hxy
    change B*ᵥx=B*ᵥy at hxy
    rw [he,he] at hxy
    apply b.equivFun.symm.injective
    exact Subtype.ext hxy
  · intro x
    rw [he]
    exact (b.equivFun.symm x).property
  · intro v hv
    refine ⟨b.equivFun ⟨v,hv⟩,?_⟩
    rw [he,b.equivFun.symm_apply_apply]

end Paper002.Moment.BurstWindow
