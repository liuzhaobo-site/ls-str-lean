import LegacyPaper002.BurstGram
import Mathlib.LinearAlgebra.Matrix.ToLin
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

noncomputable def plantHistoryMap (p q : ℕ) (truth : Vec (p+(q+1))) :
    Vec (p+(q+1)) →ₗ[ℝ] Vec (p+(q+1)) where
  toFun z:=Fin.append
    (fun i : Fin p => if h : i.val=0 then z ⬝ᵥtruth else z (Fin.castAdd (q+1) ⟨i.val-1,by omega⟩))
    (Fin.cons 0 (fun j : Fin q => if h : j.val=0 then 0 else
      z (Fin.natAdd p (⟨j.val-1,by omega⟩ : Fin q).succ)))
  map_add' z v := by
    ext i
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left,Pi.add_apply]
      split <;> simp [add_dotProduct]
    | right j =>
      induction j using Fin.cases with
      | zero => simp
      | succ j => simp only [Fin.append_right,Fin.cons_succ,Pi.add_apply];split <;> simp
  map_smul' a z := by
    ext i
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      split <;> simp [smul_dotProduct,smul_eq_mul]
    | right j =>
      induction j using Fin.cases with
      | zero => simp
      | succ j => simp only [Fin.append_right,Fin.cons_succ,Pi.smul_apply,smul_eq_mul,RingHom.id_apply];split <;> simp

noncomputable def plantInputVector (p q : ℕ) (truth : Vec (p+(q+1))) : Vec (p+(q+1)) :=
  Fin.append (fun i : Fin p => if i.val=0 then truth (Fin.natAdd p 0) else 0)
    (Fin.cons 0 (fun j : Fin q => if j.val=0 then 1 else 0))

noncomputable def plantNoiseVector (p q : ℕ) : Vec (p+(q+1)) :=
  Fin.append (fun i : Fin p => if i.val=0 then 1 else 0) 0

noncomputable def plantDirectVector (p q : ℕ) : Vec (p+(q+1)) :=
  Fin.append 0 (Fin.cons 1 0)

theorem regressor_history_decomposition (p q : ℕ) (s : ClosedState p q) (u : ℝ) :
    closedRegressor p q s u=closedRegressor p q s 0+u • plantDirectVector p q := by
  ext i
  induction i using Fin.addCases with
  | left i => simp [closedRegressor,plantDirectVector]
  | right j =>
    induction j using Fin.cases with
    | zero => simp [closedRegressor,plantDirectVector]
    | succ j => simp [closedRegressor,plantDirectVector]

theorem plant_history_step (p q : ℕ) (truth : Vec (p+(q+1))) (s : ClosedState p q) (r w : ℝ) :
    closedRegressor p q (closedStep p q truth s r w) 0=
      (LinearMap.toMatrix' (plantHistoryMap p q truth))*ᵥ(closedRegressor p q s 0)+
        (closedInput p q s r) • plantInputVector p q truth+w • plantNoiseVector p q := by
  rw [LinearMap.toMatrix'_mulVec]
  have hout : closedPhi p q s r ⬝ᵥtruth=closedRegressor p q s 0 ⬝ᵥtruth+
      closedInput p q s r*truth (Fin.natAdd p 0) := closed_regressor_affine p q s _ truth
  have hzL (i : Fin p) : closedRegressor p q s 0 (Fin.castAdd (q+1) i)=s.2.1 i := by
    simp [closedRegressor]
  have hzR (j : Fin q) : closedRegressor p q s 0 (Fin.natAdd p j.succ)=s.2.2 j := by
    simp [closedRegressor]
  ext i
  induction i using Fin.addCases with
  | left i =>
    rw [show closedRegressor p q (closedStep p q truth s r w) 0 (Fin.castAdd (q+1) i)=
      (closedStep p q truth s r w).2.1 i from by simp [closedRegressor]]
    simp only [plantHistoryMap,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,plantInputVector,plantNoiseVector]
    by_cases hi : i.val=0
    · simp [closedStep,pushHistory,hi,hout]
    · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hi
      simp only [dif_neg hi,if_neg hi,hzL,mul_zero,add_zero]
      simp [closedStep,pushHistory,hj]
  | right k =>
    induction k using Fin.cases with
    | zero => simp [closedRegressor,plantHistoryMap,plantInputVector,plantNoiseVector]
    | succ k =>
      rw [show closedRegressor p q (closedStep p q truth s r w) 0 (Fin.natAdd p k.succ)=
        (closedStep p q truth s r w).2.2 k from by simp [closedRegressor]]
      simp only [plantHistoryMap,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_right,Fin.cons_succ,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul,plantInputVector,plantNoiseVector,Pi.zero_apply]
      by_cases hk : k.val=0
      · simp [closedStep,pushHistory,hk]
      · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
        simp only [dif_neg hk,if_neg hk,hzR,mul_zero,add_zero]
        simp [closedStep,pushHistory,hj]

theorem actual_plant_history_recursion (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n j : ℕ) :
    closedRegressor p q (closedRun p q truth s₀ r w (n+j+1)) 0=
      (LinearMap.toMatrix' (plantHistoryMap p q truth))*ᵥ
        (closedRegressor p q (closedRun p q truth s₀ r w (n+j)) 0)+
      (closedInput p q (closedRun p q truth s₀ r w (n+j)) (r (n+j))) • plantInputVector p q truth+
        w (n+j) • plantNoiseVector p q := by
  exact plant_history_step p q truth _ _ _

end Paper002.Moment.BurstWindow
