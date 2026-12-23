import Paper.BootstrapUpdate
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem coordinate_increment_block_energies (m a : ℕ) (e f : Coordinates m a) :
    let ev:=coordinateVector e
    let fv:=coordinateVector f
    let S:=∑i : Fin m,(fv (Fin.castAdd a i)-ev (Fin.castAdd a i))^2
    let W:=∑i : Fin a,(fv (Fin.natAdd m i)-ev (Fin.natAdd m i))^2
    let B:=∑i : Fin m,(ev (Fin.castAdd a i))^2
    S+W=coordinateSquare (coordinateVector (f-e)) ∧
    S+B*W=coordinateSquare (coordinateScaling e*ᵥcoordinateVector (f-e)) := by
  dsimp only
  have hS : (∑i : Fin m,(coordinateVector f (Fin.castAdd a i)-coordinateVector e (Fin.castAdd a i))^2)=‖(f-e).1‖^2:=by
    have hh:=coordinate_square_euclidean (WithLp.ofLp ((f-e).1))
    simpa only [coordinateSquare,coordinateVector,Fin.append_left] using hh
  have hW : (∑i : Fin a,(coordinateVector f (Fin.natAdd m i)-coordinateVector e (Fin.natAdd m i))^2)=‖(f-e).2‖^2:=by
    have hh:=coordinate_square_euclidean (WithLp.ofLp ((f-e).2))
    simpa only [coordinateSquare,coordinateVector,Fin.append_right] using hh
  have hB : (∑i : Fin m,coordinateVector e (Fin.castAdd a i)^2)=‖e.1‖^2:=by
    have hh:=coordinate_square_euclidean (WithLp.ofLp e.1)
    simpa only [coordinateSquare,coordinateVector,Fin.append_left] using hh
  rw [hS,hW,hB,coordinate_vector_square,actual_coordinate_scaling,weighted_coordinate_vector_square]
  exact ⟨rfl,rfl⟩

end GramCov.LocalEnergy
