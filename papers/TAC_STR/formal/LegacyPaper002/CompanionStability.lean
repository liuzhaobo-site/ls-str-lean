import LegacyPaper002.CompanionNorm

set_option autoImplicit false
open Matrix Polynomial
namespace Paper002.Moment

theorem seminorm_finite_sum {d : ℕ} (p : Seminorm ℝ (Vec d)) (s : Finset (Fin d))
    (f : Fin d → Vec d) : p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,map_zero,le_refl]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (map_add_le_add p _ _).trans (add_le_add_left ih _)

theorem seminorm_coordinate_bound {d : ℕ} (p : Seminorm ℝ (Vec d)) (x : Vec d) :
    p x ≤ (∑ i : Fin d, p (Pi.single i 1))*coordinateAbs x := by
  have hdec : x=∑ i : Fin d, x i • (Pi.single i (1:ℝ) : Vec d) := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = p (∑ i : Fin d, x i • (Pi.single i (1:ℝ) : Vec d)) := congrArg p hdec
    _ ≤ ∑ i : Fin d, p (x i • (Pi.single i (1:ℝ) : Vec d)) := seminorm_finite_sum p _ _
    _ = ∑ i : Fin d, |x i| *p (Pi.single i 1) := by simp only [map_smul_eq_mul,Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, coordinateAbs x*p (Pi.single i 1) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)) (apply_nonneg p _)
    _ = _ := by rw [←Finset.mul_sum,mul_comm]

theorem companion_strict_norm {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0) :
    ∃ C κ : ℝ, 1 < C ∧ 0 < κ ∧ κ < 1 ∧
      (∀ x : Vec (q+1), ‖WithLp.toLp 2 x‖ ≤ companionNorm b hB x) ∧
      (∀ x : Vec (q+1), companionNorm b hB x ≤ C*coordinateAbs x) ∧
      (∀ x : Vec (q+1), companionNorm b hB (inputCompanion b x) ≤ κ*companionNorm b hB x) := by
  let C : ℝ := 2+∑ i : Fin (q+1), companionNorm b hB (Pi.single i 1)
  have hC : 1 < C := by
    have hs : 0 ≤ ∑ i : Fin (q+1), companionNorm b hB (Pi.single i 1) :=
      Finset.sum_nonneg (fun i _ => apply_nonneg _ _)
    dsimp only [C]
    linarith
  have hC0 : 0 < C := by linarith
  have hbnd (x : Vec (q+1)) : companionNorm b hB x ≤ C*coordinateAbs x :=
    (seminorm_coordinate_bound (companionNorm b hB) x).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [C];linarith) (Finset.sum_nonneg (fun i _ => abs_nonneg (x i))))
  refine ⟨C,1-1/C,hC,sub_pos.mpr ((div_lt_one hC0).mpr hC),?_,?_,hbnd,?_⟩
  · exact sub_lt_self _ (div_pos zero_lt_one hC0)
  · intro x
    exact (euclidean_norm_le_coordinate_abs x).trans (companion_norm_lower b hB x)
  · intro x
    rw [companion_norm_shift]
    have hh : companionNorm b hB x/C ≤ coordinateAbs x := (div_le_iff₀ hC0).mpr (by simpa only [mul_comm] using hbnd x)
    simp only [div_eq_mul_inv] at hh ⊢
    nlinarith

noncomputable def companionRowDistance {q : ℕ} (b θ : Vec (q+1)) : ℝ :=
  ∑ i : Fin q, |(θ 0)⁻¹*θ i.succ-(b 0)⁻¹*b i.succ|

theorem companion_difference_coordinate_bound {q : ℕ} (b θ x : Vec (q+1)) :
    coordinateAbs (inputCompanion θ x-inputCompanion b x) ≤
      companionRowDistance b θ*coordinateAbs x := by
  have he : coordinateAbs (inputCompanion θ x-inputCompanion b x)=
      |∑ i : Fin q, ((θ 0)⁻¹*θ i.succ-(b 0)⁻¹*b i.succ)*x i.castSucc| := by
    simp only [coordinateAbs,Fin.sum_univ_succ,inputCompanion,Pi.sub_apply,
      Fin.cons_zero,Fin.cons_succ,sub_self,abs_zero,Finset.sum_const_zero,add_zero]
    rw [←abs_neg]
    congr 1
    simp only [dotProduct,Fin.tail,Fin.init,Finset.mul_sum,sub_mul,neg_mul,
      Finset.sum_sub_distrib,Finset.sum_neg_distrib]
    ring
  rw [he,companionRowDistance,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i.castSucc)) (abs_nonneg _)))

end Paper002.Moment
