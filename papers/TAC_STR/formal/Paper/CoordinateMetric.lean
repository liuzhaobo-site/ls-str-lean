import Paper.QuotientDerivative

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.FrozenTracking

noncomputable def coordinateVector {m a : ℕ} (e : Coordinates m a) : Vec (m+a):=
  Fin.append (WithLp.ofLp e.1) (WithLp.ofLp e.2)

noncomputable def weightedCoordinateVector {m a : ℕ} (e v : Coordinates m a) : Vec (m+a):=
  Fin.append (WithLp.ofLp v.1) (‖e.1‖ • WithLp.ofLp v.2)

noncomputable def coordinateScaling {m a : ℕ} (e : Coordinates m a) : Mat (m+a):=
  Matrix.diagonal (Fin.append (fun _ : Fin m=>(1:ℝ)) (fun _ : Fin a=>‖e.1‖))

theorem coordinate_vector_square {m a : ℕ} (e : Coordinates m a) :
    coordinateSquare (coordinateVector e)=‖e.1‖^2+‖e.2‖^2 := by
  have h1:=coordinate_square_euclidean (WithLp.ofLp e.1)
  have h2:=coordinate_square_euclidean (WithLp.ofLp e.2)
  change (∑ i : Fin m,(e.1 i)^2)=‖e.1‖^2 at h1
  change (∑ i : Fin a,(e.2 i)^2)=‖e.2‖^2 at h2
  simpa only [coordinateSquare,coordinateVector,Fin.sum_univ_add,Fin.append_left,
    Fin.append_right] using congrArg₂ (·+·) h1 h2

theorem coordinate_norm_square_domination {m a : ℕ} (e : Coordinates m a) :
    ‖e‖^2≤coordinateSquare (coordinateVector e) := by
  rw [coordinate_vector_square,Prod.norm_def]
  rcases le_total ‖e.1‖ ‖e.2‖ with h|h
  · rw [max_eq_right h]
    linarith [sq_nonneg ‖e.1‖]
  · rw [max_eq_left h]
    linarith [sq_nonneg ‖e.2‖]

theorem weighted_coordinate_vector_square {m a : ℕ} (e v : Coordinates m a) :
    coordinateSquare (weightedCoordinateVector e v)=‖v.1‖^2+‖e.1‖^2*‖v.2‖^2 := by
  have h1:=coordinate_square_euclidean (WithLp.ofLp v.1)
  have h2:=coordinate_square_euclidean (WithLp.ofLp v.2)
  change (∑ i : Fin m,(v.1 i)^2)=‖v.1‖^2 at h1
  change (∑ i : Fin a,(v.2 i)^2)=‖v.2‖^2 at h2
  simp only [coordinateSquare,weightedCoordinateVector,Fin.sum_univ_add,
    Fin.append_left,Fin.append_right,Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum]
  simp only [PiLp.ofLp_apply]
  rw [h1,h2]

theorem actual_coordinate_scaling {m a : ℕ} (e v : Coordinates m a) :
    coordinateScaling e *ᵥcoordinateVector v=weightedCoordinateVector e v := by
  unfold coordinateScaling
  ext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
    simp [coordinateVector,weightedCoordinateVector,Matrix.mulVec_diagonal]

end GramCov.FrozenTracking
