import LegacyPaper002.BurstCoordinatesSource
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

theorem direct_vector_pairing (p q : ℕ) (z : Vec (p+(q+1))) :
    plantDirectVector p q ⬝ᵥz=z (Fin.natAdd p 0) := by
  simp only [plantDirectVector,dotProduct,Fin.sum_univ_add,Fin.sum_univ_succ,Fin.append_left,
    Fin.append_right,Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,zero_mul,one_mul,Finset.sum_const_zero,zero_add,add_zero]

theorem plant_matrix_zero_gain (p q : ℕ) (truth z : Vec (p+(q+1))) :
    (actualPlantMatrix p q truth*ᵥz) (Fin.natAdd p 0)=0 := by
  rw [actualPlantMatrix,LinearMap.toMatrix'_mulVec]
  simp [plantHistoryMap]

theorem impulse_zero_gain_succ (p q : ℕ) (truth : Vec (p+(q+1))) (j : ℕ) :
    actualInputImpulse p q truth (j+1) (Fin.natAdd p 0)=0 := by
  change ((actualPlantMatrix p q truth)^j*ᵥplantInputVector p q truth) (Fin.natAdd p 0)=0
  cases j with
  | zero => simp [plantInputVector]
  | succ j =>
    rw [pow_succ',←Matrix.mulVec_mulVec]
    exact plant_matrix_zero_gain p q truth _

noncomputable def freePlantMatrix (p q : ℕ) (truth : Vec (p+(q+1))) : Mat (p+(q+1)) :=
  actualPlantMatrix p q truth+vecMulVec
    (plantInputVector p q truth-actualPlantMatrix p q truth*ᵥplantDirectVector p q) (plantDirectVector p q)

theorem free_plant_direct (p q : ℕ) (truth : Vec (p+(q+1))) :
    freePlantMatrix p q truth*ᵥplantDirectVector p q=plantInputVector p q truth := by
  rw [freePlantMatrix,Matrix.add_mulVec,Matrix.vecMulVec_mulVec,direct_vector_pairing]
  simp only [plantDirectVector,Fin.append_right,Fin.cons_zero,one_smul,op_smul_eq_smul]
  abel

theorem free_plant_on_zero_gain (p q : ℕ) (truth z : Vec (p+(q+1)))
    (hz : z (Fin.natAdd p 0)=0) :
    freePlantMatrix p q truth*ᵥz=actualPlantMatrix p q truth*ᵥz := by
  rw [freePlantMatrix,Matrix.add_mulVec,Matrix.vecMulVec_mulVec,direct_vector_pairing,hz]
  simp

theorem actual_impulse_is_orbit (p q : ℕ) (truth : Vec (p+(q+1))) (j : ℕ) :
    actualInputImpulse p q truth j=(freePlantMatrix p q truth)^j*ᵥplantDirectVector p q := by
  induction j with
  | zero => simp [actualInputImpulse,inputImpulse]
  | succ j ih =>
    rw [pow_succ',←Matrix.mulVec_mulVec,←ih]
    cases j with
    | zero =>
      simpa [actualInputImpulse,inputImpulse] using (free_plant_direct p q truth).symm
    | succ j =>
      rw [free_plant_on_zero_gain p q truth _ (impulse_zero_gain_succ p q truth j)]
      change (actualPlantMatrix p q truth)^(j+1)*ᵥplantInputVector p q truth=
        actualPlantMatrix p q truth*ᵥ((actualPlantMatrix p q truth)^j*ᵥplantInputVector p q truth)
      rw [pow_succ',←Matrix.mulVec_mulVec]

end Paper002.Moment.BurstWindow
