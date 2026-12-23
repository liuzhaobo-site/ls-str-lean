import LegacyPaper002.BurstFreeCoordinates
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

noncomputable def actualImpulseOutput (p q : ℕ) (truth : Vec (p+(q+1))) (n : ℕ) : ℝ :=
  actualInputImpulse p q truth n ⬝ᵥtruth

theorem actual_impulse_recursion (p q : ℕ) (truth : Vec (p+(q+1))) (n : ℕ) :
    actualInputImpulse p q truth (n+1)=freePlantMatrix p q truth*ᵥactualInputImpulse p q truth n := by
  rw [actual_impulse_is_orbit,pow_succ',←Matrix.mulVec_mulVec,←actual_impulse_is_orbit]

theorem actual_impulse_input_coordinate (p q : ℕ) (truth : Vec (p+(q+1))) (n : ℕ) (k : Fin (q+1)) :
    actualInputImpulse p q truth n (Fin.natAdd p k)=if k.val=n then 1 else 0 := by
  induction n generalizing k with
  | zero =>
    induction k using Fin.cases with
    | zero => simp [actualInputImpulse,inputImpulse,plantDirectVector]
    | succ k => simp [actualInputImpulse,inputImpulse,plantDirectVector]
  | succ n ih =>
    rw [actual_impulse_recursion,free_plant_input_coordinate]
    induction k using Fin.cases with
    | zero => simp
    | succ k =>
      simp only [Fin.cons_succ,ih]
      have hval : k.castSucc.val=k.val := rfl
      simp only [hval,Fin.val_succ]
      simp only [Nat.add_right_cancel_iff]

theorem actual_impulse_output_coordinate (p q : ℕ) (truth : Vec (p+(q+1))) (n : ℕ) (i : Fin p) :
    actualInputImpulse p q truth n (Fin.castAdd (q+1) i)=
      if i.val+1≤n then actualImpulseOutput p q truth (n-(i.val+1)) else 0 := by
  induction n generalizing i with
  | zero => simp [actualInputImpulse,inputImpulse,plantDirectVector]
  | succ n ih =>
    rw [actual_impulse_recursion,free_plant_output_coordinate]
    by_cases hi : i.val=0
    · simp [hi,actualImpulseOutput]
    · simp only [dif_neg hi,ih]
      have heq : ((⟨i.val-1,by omega⟩ : Fin p).val+1)=i.val := by
        change (i.val-1)+1=i.val
        omega
      simp only [heq]
      split_ifs with h1 h2 h2
      · congr 1;omega
      · omega
      · omega
      · rfl

end Paper002.Moment.BurstWindow
