import LegacyPaper002.FirComparison
import TAC.FirNew
import LegacyPaper002.GuoBursts
namespace TAC.Fir12
open Paper002 Paper002.Moment
-- main.tex 193, 644–648. Beyond the q relevant inputs, arbitrary older
-- entries can be set to zero without changing the control or estimates.
noncomputable def pad (q : ℕ) (s : ClosedState 0 q) : ClosedState 0 q :=
  (s.1,(s.2.1,fun i => if i < q then s.2.2 i else 0))

theorem padding_measurable (q : ℕ) : Measurable (pad q) := by
  refine measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk ?_)
  apply measurable_pi_lambda
  intro i
  by_cases h : i < q
  · simpa only [if_pos h] using (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd :
      Measurable (fun s : ClosedState 0 q => s.2.2))
  · simp only [if_neg h]; exact measurable_const

theorem padding_history (q : ℕ) (s : ClosedState 0 q) :
    GuoBursts.physicalHistorySquare 0 q (pad q s) = GuoBursts.physicalHistorySquare 0 q s := by
  simp [GuoBursts.physicalHistorySquare,pad]

theorem padding (q : ℕ) (θ : Vec (0+(q+1))) (s : ClosedState 0 q) (r w : ℕ → ℝ) (n : ℕ) :
    let a := closedRun 0 q θ (pad q s) r w n
    let b := closedRun 0 q θ s r w n
    a.1 = b.1 ∧ closedPhi 0 q a (r n) = closedPhi 0 q b (r n) := by
  let a := closedRun 0 q θ (pad q s) r w
  let b := closedRun 0 q θ s r w
  have aux (j) (he : (a j).1 = (b j).1)
      (hu : ∀ i : ℕ, i < q → (a j).2.2 i = (b j).2.2 i) :
      closedPhi 0 q (a j) (r j) = closedPhi 0 q (b j) (r j) ∧
      closedInput 0 q (a j) (r j) = closedInput 0 q (b j) (r j) := by
    have hh : (fun i : Fin q => (a j).2.2 i) = fun i : Fin q => (b j).2.2 i :=
      funext fun i => hu _ i.isLt
    have hy : (fun i : Fin 0 => (a j).2.1 i) = fun i : Fin 0 => (b j).2.1 i :=
      funext fun i => Fin.elim0 i
    simp only [closedPhi,closedInput,closedRegressor,closedGain,hh,hy,he,and_self]
  have hi (j) : (a j).1 = (b j).1 ∧ ∀ i : ℕ, i < q → (a j).2.2 i = (b j).2.2 i := by
    induction j with
    | zero => exact ⟨rfl,fun i hi => if_pos hi⟩
    | succ j ih =>
      obtain ⟨hφ,hinput⟩ := aux j ih.1 ih.2
      change (closedStep 0 q θ (a j) (r j) (w j)).1 = (closedStep 0 q θ (b j) (r j) (w j)).1 ∧ _
      refine ⟨by simp only [closedStep,hφ,ih.1],?_⟩
      rintro (_|i) hi
      · exact hinput
      · exact ih.2 i (by omega)
  exact ⟨(hi n).1,(aux n (hi n).1 (hi n).2).1⟩


-- main.tex 644–648. A row from a negative time only uses the padded history.
theorem padding_past (q : ℕ) (θ : Vec (0+(q+1))) (s : ClosedState 0 q) (r w : ℕ → ℝ)
    (c L : ℝ) (hinit : 1 + GuoBursts.physicalHistorySquare 0 q s ≤ c*L)
    (j : ℕ) (i : Fin (0+(q+1))) (hj : j < i.val) (k : Fin (0+(q+1))) :
    |TAC.FirNew.past q θ (pad q s) r w j i k| ≤ Real.sqrt (c*L) := by
  have hshift (n t : ℕ) :
      (closedRun 0 q θ (pad q s) r w n).2.2 (n+t) = (pad q s).2.2 t := by
    induction n with
    | zero => simp [closedRun]
    | succ n ih => rw [Nat.succ_add]; exact ih
  let t := i.val + k.val - (j+1)
  unfold TAC.FirNew.past
  rw [show i.val + k.val = j+1+t by unfold t; omega,hshift]
  by_cases ht : t < q
  · apply Real.le_sqrt_of_sq_le
    simp only [pad,if_pos ht,sq_abs]
    have hx := Finset.single_le_sum (f:=fun a : Fin q => (s.2.2 a)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨t,ht⟩ : Fin q))
    simp only [GuoBursts.physicalHistorySquare,Finset.univ_eq_empty,Finset.sum_empty,zero_add] at hinit
    exact hx.trans ((le_add_of_nonneg_left zero_le_one).trans hinit)
  · simp [pad,ht,Real.sqrt_nonneg]


open Matrix
-- main.tex 586–591. Each ideal row is dominated by its comparison matrix.
theorem row_bound {d : ℕ} (H : ℕ → Mat d) (z : ℕ → Vec d) (lam : ℕ → ℝ)
    (ρ c L ν : ℝ) (hr : 0 ≤ ρ) (hc : 0 ≤ c) (hl : 0 ≤ L)
    (h0 : H 0 = (c*L) • 1 + vecMulVec (z 0) (z 0))
    (ha : ∀ i, 0 ≤ lam i)
    (hu : ∀ i, H (i+1) = ρ • H i + vecMulVec (z (i+1)) (z (i+1)) + (L*lam i^ν) • 1)
    (hp : ∀ i, (H i).PosSemidef) (i : ℕ) (x : Vec d) :
    (x ⬝ᵥ z i)^2 ≤ energy (H i) x := by
  have hn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  cases i with
  | zero =>
    simp only [energy,h0,add_mulVec,dotProduct_add,outer_quadratic,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,one_mulVec]
    exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg hc hl) hn)
  | succ i =>
    have hx : 0 ≤ x ⬝ᵥ (H i *ᵥ x) := by simpa using (hp i).2 x
    simp only [energy,hu i,add_mulVec,dotProduct_add,outer_quadratic,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,one_mulVec]
    exact (le_add_of_nonneg_left (mul_nonneg hr hx)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hl (Real.rpow_nonneg (ha i) _)) hn))

end TAC.Fir12
