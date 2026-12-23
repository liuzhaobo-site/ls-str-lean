import Paper.SourceInverseCoordinates
set_option autoImplicit false
namespace GramCov.RecordMeasure
open Matrix
open scoped BigOperators

theorem reindexed_dot_product {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (x y : m → ℝ) :
    (fun j=>x (e.symm j)) ⬝ᵥ(fun j=>y (e.symm j))=x ⬝ᵥy := by
  exact (Fintype.sum_equiv e (fun i=>x i*y i)
    (fun j=>x (e.symm j)*y (e.symm j)) (fun i=>by simp only [Equiv.symm_apply_apply])).symm

theorem reindexed_quadratic_form {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (A : Matrix m m ℝ) (x : m → ℝ) :
    (fun j=>x (e.symm j)) ⬝ᵥ((Matrix.reindex e e A)*ᵥ(fun j=>x (e.symm j)))=x ⬝ᵥ(A*ᵥx) := by
  have he : (Matrix.reindex e e A)*ᵥ(fun j=>x (e.symm j))=
      fun j=>(A*ᵥx) (e.symm j) := by
    have hh:=Matrix.submatrix_mulVec_equiv A (fun j=>x (e.symm j)) e.symm e.symm
    simpa only [Function.comp_def,Equiv.symm_symm,Equiv.symm_apply_apply] using hh
  rw [he,reindexed_dot_product]

theorem reindexed_quadratic_lower {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (A : Matrix m m ℝ) (K : ℝ)
    (hlower : ∀ x : m → ℝ,K*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(A*ᵥx)) :
    ∀ x : n → ℝ,K*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ((Matrix.reindex e e A)*ᵥx) := by
  intro x
  have hh:=hlower (fun i=>x (e i))
  have he : (fun j=>x (e (e.symm j)))=x := by funext j;rw [Equiv.apply_symm_apply]
  have hq:=reindexed_quadratic_form e A (fun i=>x (e i))
  rw [he] at hq
  have hn:=euclidean_norm_equiv_reindex e (fun i=>x (e i))
  rw [he] at hn
  rw [hq,hn]
  exact hh

end GramCov.RecordMeasure
