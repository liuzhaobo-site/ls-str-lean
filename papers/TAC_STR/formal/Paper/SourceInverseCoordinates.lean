import Paper.SourceRecordEntry
import Paper.BlockProjection
import Paper.ScoreComparison
import Mathlib.LinearAlgebra.Matrix.Reindex
set_option autoImplicit false
namespace GramCov.RecordMeasure
open Matrix GramCov.LocalEnergy
open scoped BigOperators

theorem euclidean_norm_equiv_reindex {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (x : m → ℝ) :
    ‖WithLp.toLp 2 (fun j=>x (e.symm j))‖=‖WithLp.toLp 2 x‖ := by
  exact (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).norm_map (WithLp.toLp 2 x)

theorem euclidean_operator_reindex_le {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    [DecidableEq m] [DecidableEq n] [DecidableEq m'] [DecidableEq n']
    (e : m ≃ m') (f : n ≃ n') (A : Matrix m n ℝ) :
    ‖euclideanOperator (Matrix.reindex e f A)‖≤‖euclideanOperator A‖ := by
  apply (euclideanOperator (Matrix.reindex e f A)).opNorm_le_bound (norm_nonneg _)
  intro x
  change ‖WithLp.toLp 2 ((Matrix.reindex e f A)*ᵥWithLp.ofLp x)‖≤‖euclideanOperator A‖*‖x‖
  have he : (Matrix.reindex e f A)*ᵥWithLp.ofLp x=
      fun i=>(A*ᵥ(fun j=>WithLp.ofLp x (f j))) (e.symm i) := by
    exact Matrix.submatrix_mulVec_equiv A (WithLp.ofLp x) e.symm f.symm
  rw [he,euclidean_norm_equiv_reindex e]
  have hn:=euclidean_norm_equiv_reindex f.symm (WithLp.ofLp x)
  have hb:=(euclideanOperator A).le_opNorm (WithLp.toLp 2 (fun j=>WithLp.ofLp x (f j)))
  rw [euclidean_operator_apply] at hb
  change ‖WithLp.toLp 2 (fun j=>WithLp.ofLp x (f j))‖=‖x‖ at hn
  rw [hn] at hb
  exact hb

theorem euclidean_operator_reindex_norm {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    [DecidableEq m] [DecidableEq n] [DecidableEq m'] [DecidableEq n']
    (e : m ≃ m') (f : n ≃ n') (A : Matrix m n ℝ) :
    ‖euclideanOperator (Matrix.reindex e f A)‖=‖euclideanOperator A‖ := by
  have hh:=euclidean_operator_reindex_le e.symm f.symm (Matrix.reindex e f A)
  have he : Matrix.reindex e.symm f.symm (Matrix.reindex e f A)=A := by
    ext i j
    change A (e.symm (e i)) (f.symm (f j))=A i j
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rw [he] at hh
  exact le_antisymm (euclidean_operator_reindex_le e f A) hh

theorem strong_row_operator_bound (m a : ℕ) (A : Matrix (Fin (m+a)) (Fin (m+a)) ℝ)
    (K : ℝ) (hK : 0≤K)
    (hprojected : ‖euclideanOperator ((strongEmbedding m a*(strongEmbedding m a)ᵀ)*A)‖≤K) :
    ‖euclideanOperator ((strongEmbedding m a)ᵀ*A)‖≤K := by
  let E:=strongEmbedding m a
  apply (euclideanOperator (Eᵀ*A)).opNorm_le_bound hK
  intro x
  have hs:=GramCov.ScoreComparison.embedding_projected_energy E (strong_embedding_isometry m a) (A*ᵥWithLp.ofLp x)
  have hn : ‖WithLp.toLp 2 (Eᵀ*ᵥ(A*ᵥWithLp.ofLp x))‖=
      ‖WithLp.toLp 2 ((E*Eᵀ)*ᵥ(A*ᵥWithLp.ofLp x))‖ := by
    nlinarith [norm_nonneg (WithLp.toLp 2 (Eᵀ*ᵥ(A*ᵥWithLp.ofLp x))),
      norm_nonneg (WithLp.toLp 2 ((E*Eᵀ)*ᵥ(A*ᵥWithLp.ofLp x)))]
  change ‖WithLp.toLp 2 ((Eᵀ*A)*ᵥWithLp.ofLp x)‖≤K*‖x‖
  rw [←Matrix.mulVec_mulVec,hn,Matrix.mulVec_mulVec]
  exact ((euclideanOperator ((E*Eᵀ)*A)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hprojected (norm_nonneg x))


theorem matrix_reindex_product {l m n l' m' n' : Type*}
    [Fintype m] [Fintype m'] (e : l ≃ l') (f : m ≃ m') (g : n ≃ n')
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    Matrix.reindex e g (A*B)=Matrix.reindex e f A*Matrix.reindex f g B := by
  exact (Matrix.submatrix_mul_equiv A B e.symm f.symm g.symm).symm

theorem matrix_reindex_transpose {m n m' n' : Type*}
    (e : m ≃ m') (f : n ≃ n') (A : Matrix m n ℝ) :
    Matrix.reindex f e Aᵀ=(Matrix.reindex e f A)ᵀ := by
  rfl

theorem matrix_reindex_congruence {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (e : m ≃ m') (f : n ≃ n') (Γ : Matrix m n ℝ) (A : Matrix m m ℝ) :
    Matrix.reindex f f (Γᵀ*A*Γ)=
      (Matrix.reindex e f Γ)ᵀ*Matrix.reindex e e A*Matrix.reindex e f Γ := by
  rw [matrix_reindex_product f e f,matrix_reindex_product f e e,matrix_reindex_transpose]

theorem reindexed_strong_projection (m a : ℕ) :
    Matrix.reindex (finSumFinEquiv : Fin m ⊕Fin a ≃Fin (m+a)) finSumFinEquiv
      (strongProjection (Fin m) (Fin a))=strongEmbedding m a*(strongEmbedding m a)ᵀ := by
  ext i j
  refine Fin.addCases (fun b=>?_) (fun b=>?_) i
  all_goals refine Fin.addCases (fun c=>?_) (fun c=>?_) j
  all_goals simp [Matrix.reindex_apply,Matrix.submatrix_apply,strongProjection,strongEmbedding,
    Matrix.mul_apply,Matrix.transpose_apply,Matrix.fromBlocks,Matrix.one_apply,Fin.sum_univ_add,
    finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,eq_comm]

theorem strong_inverse_reindex_bound (m a : ℕ)
    (A : Matrix (Fin m ⊕Fin a) (Fin m ⊕Fin a) ℝ) :
    ‖euclideanOperator ((strongEmbedding m a)ᵀ*
      (Matrix.reindex (finSumFinEquiv : Fin m ⊕Fin a ≃Fin (m+a)) finSumFinEquiv A)⁻¹)‖≤
      ‖euclideanOperator (strongProjection (Fin m) (Fin a)*A⁻¹)‖ := by
  have he : ‖euclideanOperator ((strongEmbedding m a*(strongEmbedding m a)ᵀ)*
      (Matrix.reindex (finSumFinEquiv : Fin m ⊕Fin a ≃Fin (m+a)) finSumFinEquiv A)⁻¹)‖=
      ‖euclideanOperator (strongProjection (Fin m) (Fin a)*A⁻¹)‖ := by
    rw [←reindexed_strong_projection,Matrix.inv_reindex,←matrix_reindex_product]
    exact euclidean_operator_reindex_norm _ _ _
  exact strong_row_operator_bound m a _ _ (norm_nonneg _) he.le

end GramCov.RecordMeasure
