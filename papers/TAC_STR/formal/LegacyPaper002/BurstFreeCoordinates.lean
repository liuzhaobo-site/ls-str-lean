import LegacyPaper002.BurstKernelOrbit
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

theorem free_plant_output_coordinate (p q : ℕ) (truth z : Vec (p+(q+1))) (i : Fin p) :
    (freePlantMatrix p q truth*ᵥz) (Fin.castAdd (q+1) i)=
      if h : i.val=0 then z ⬝ᵥtruth else z (Fin.castAdd (q+1) ⟨i.val-1,by omega⟩) := by
  rw [freePlantMatrix,Matrix.add_mulVec,Matrix.vecMulVec_mulVec,direct_vector_pairing]
  simp only [op_smul_eq_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    actualPlantMatrix,LinearMap.toMatrix'_mulVec,plantInputVector,Fin.append_left,
    plantHistoryMap,LinearMap.coe_mk,AddHom.coe_mk]
  by_cases hi : i.val=0
  · simp [hi,direct_vector_pairing]
  · simp only [dif_neg hi,if_neg hi,plantDirectVector,Fin.append_left,Pi.zero_apply]
    ring

theorem free_plant_input_coordinate (p q : ℕ) (truth z : Vec (p+(q+1))) (k : Fin (q+1)) :
    (freePlantMatrix p q truth*ᵥz) (Fin.natAdd p k)=
      (Fin.cons (0:ℝ) (fun j : Fin q => z (Fin.natAdd p j.castSucc)) : Fin (q+1) → ℝ) k := by
  rw [freePlantMatrix,Matrix.add_mulVec,Matrix.vecMulVec_mulVec,direct_vector_pairing]
  simp only [op_smul_eq_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    actualPlantMatrix,LinearMap.toMatrix'_mulVec,plantInputVector,Fin.append_right,
    plantHistoryMap,LinearMap.coe_mk,AddHom.coe_mk]
  induction k using Fin.cases with
  | zero => simp
  | succ j =>
    simp only [Fin.cons_succ]
    by_cases hj : j.val=0
    · have he : j.castSucc=(0:Fin (q+1)) := Fin.ext hj
      simp [hj,he]
    · have hidx : (⟨j.val-1,by omega⟩ : Fin q).succ=j.castSucc := by
        apply Fin.ext
        change (j.val-1)+1=j.val
        omega
      simp only [dif_neg hj,if_neg hj,hidx,plantDirectVector,Fin.append_right]
      have hneq : j.castSucc≠(0:Fin (q+1)) := by intro hh;apply hj;exact congrArg Fin.val hh
      obtain ⟨a,ha⟩ := Fin.exists_succ_eq_of_ne_zero hneq
      rw [←ha,Fin.cons_succ]
      simp


end Paper002.Moment.BurstWindow
