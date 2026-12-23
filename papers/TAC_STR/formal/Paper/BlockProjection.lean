import Paper.CoordinateMetric
import Paper.ProjectionGain

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment GramCov.FrozenTracking GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy

noncomputable def strongEmbedding (m a : ℕ) : Matrix (Fin (m+a)) (Fin m) ℝ:=
  fun i j=>Fin.addCases (fun k=>if k=j then 1 else 0) (fun _=>0) i

theorem strong_embedding_action (m a : ℕ) (x : Vec m) :
    strongEmbedding m a*ᵥx=Fin.append x 0 := by
  classical
  ext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp [strongEmbedding,Matrix.mulVec,dotProduct]

theorem strong_embedding_transpose_action (m a : ℕ) (x : Vec (m+a)) :
    (strongEmbedding m a)ᵀ*ᵥx=fun j=>x (Fin.castAdd a j) := by
  classical
  ext j
  simp [strongEmbedding,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fin.sum_univ_add]

theorem strong_embedding_isometry (m a : ℕ) :
    (strongEmbedding m a)ᵀ*strongEmbedding m a=1 := by
  classical
  ext i j
  simp [strongEmbedding,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_add,Matrix.one_apply,eq_comm]

theorem strong_embedding_coordinate (m a : ℕ) (e : Coordinates m a) :
    (strongEmbedding m a)ᵀ*ᵥcoordinateVector e=WithLp.ofLp e.1 := by
  rw [strong_embedding_transpose_action]
  ext i
  simp only [coordinateVector,Fin.append_left]

theorem actual_block_scaling (m a : ℕ) (e : Coordinates m a) :
    projectionScale (strongEmbedding m a*(strongEmbedding m a)ᵀ) ‖e.1‖=coordinateScaling e := by
  classical
  apply Matrix.ext
  intro i j
  have hact (x : Vec (m+a)) :
      projectionScale (strongEmbedding m a*(strongEmbedding m a)ᵀ) ‖e.1‖*ᵥx=coordinateScaling e*ᵥx := by
    rw [projectionScale,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
      ←Matrix.mulVec_mulVec,strong_embedding_transpose_action,strong_embedding_action]
    ext r
    refine Fin.addCases (fun k=>?_) (fun k=>?_) r <;>
      simp [coordinateScaling,Matrix.mulVec_diagonal]
  have hh:=congrFun (hact (Pi.single j 1)) i
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using hh

end GramCov.LocalEnergy
