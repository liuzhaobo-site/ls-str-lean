import Paper.SourceFirCombinedEntryLimit
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real Matrix MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment.BurstWindow
open scoped Topology BigOperators
namespace GramCov.FirCooling

-- main.tex:314-315,358-365. The actual smallest eigenvalue is the exact measurable information scale.
theorem smallest_eigenvalue_quadratic_bound {d : ℕ} (hd : 0<d) (A : Mat d) (hA : A.IsHermitian) :
    ∀x : Vec d,smallestEigenvalue hd A hA*coordinateSquare x≤x ⬝ᵥ(A*ᵥx) := by
  classical
  let L:=smallestEigenvalue hd A hA
  let U : Mat d:=hA.eigenvectorUnitary
  have hdiag : (Matrix.diagonal (fun i=>hA.eigenvalues i-L)).PosSemidef:=by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    exact sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))
  have hconst : Matrix.diagonal (fun _ : Fin d=>L)=L • (1:Mat d):=by
    ext i j
    simp only [Matrix.diagonal_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    split_ifs <;> simp
  have heq : U*Matrix.diagonal (fun i=>hA.eigenvalues i-L)*(star U)=A-L • (1:Mat d):=by
    rw [show Matrix.diagonal (fun i=>hA.eigenvalues i-L)=
      Matrix.diagonal hA.eigenvalues-Matrix.diagonal (fun _=>L) from (Matrix.diagonal_sub _ _).symm]
    rw [Matrix.mul_sub,Matrix.sub_mul,hconst,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
    have hu : U*star U=(1:Mat d):=unitary.coe_mul_star_self hA.eigenvectorUnitary
    rw [hu]
    have hs : U*Matrix.diagonal hA.eigenvalues*star U=A:=by
      simpa only [U,Function.comp_def,RCLike.ofReal_real_eq_id] using hA.spectral_theorem.symm
    rw [hs]
  have hpos : (A-L • (1:Mat d)).PosSemidef:=by
    rw [←heq]
    exact hdiag.mul_mul_conjTranspose_same U
  intro x
  have hh:=hpos.2 x
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul] at hh
  have hsq : x ⬝ᵥx=coordinateSquare x:=by
    simp only [dotProduct,coordinateSquare,pow_two]
  rw [hsq] at hh
  exact sub_nonneg.mp hh

theorem smallest_eigenvalue_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d : ℕ} (hd : 0<d) (A : Ω→Mat d) (hAm : Measurable A) (hA : ∀ω,(A ω).IsHermitian) :
    Measurable (fun ω=>smallestEigenvalue hd (A ω) (hA ω)) := by
  apply measurable_of_Ici
  intro a
  let C : Set (Mat d):={B|∀x : Vec d,a*coordinateSquare x≤x ⬝ᵥ(B*ᵥx)}
  have hC : IsClosed C:=by
    simp only [C,Set.setOf_forall]
    apply isClosed_iInter
    intro x
    exact isClosed_le continuous_const (by
      simp only [dotProduct,Matrix.mulVec]
      fun_prop)
  have heq : (fun ω=>smallestEigenvalue hd (A ω) (hA ω)) ⁻¹' Ici a=A ⁻¹' C:=by
    ext ω
    constructor
    · intro hω x
      exact (mul_le_mul_of_nonneg_right hω (Finset.sum_nonneg (fun i _=>sq_nonneg _))).trans
        (smallest_eigenvalue_quadratic_bound hd (A ω) (hA ω) x)
    · intro hω
      apply smallest_eigenvalue_quadratic_lower hd (A ω) (hA ω) a
      intro x
      simpa only [←coordinate_square_euclidean] using hω x
  rw [heq]
  exact hC.measurableSet.preimage hAm
end GramCov.FirCooling
