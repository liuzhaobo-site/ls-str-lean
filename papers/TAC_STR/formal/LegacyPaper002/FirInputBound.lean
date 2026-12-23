import LegacyPaper002.CommonCompanionNorm

set_option autoImplicit false
open Matrix Polynomial
namespace Paper002.Moment

theorem input_next_affine {q : ℕ} (θ x : Vec (q+1)) (r : ℝ) :
    inputNext θ r x=inputCompanion θ x+(r/θ 0) • (Pi.single 0 (1:ℝ) : Vec (q+1)) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [inputNext,inputCompanion,Fin.cons_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same]
    ring
  · simp [inputNext,inputCompanion,Pi.single_apply]

theorem actual_fir_initial_recursion (q : ℕ) (s : ClosedState 0 q) (r : ℝ) :
    firActualRegressor q s r=inputNext (firActualParameter q s) r (Fin.snoc (fun i : Fin q => s.2.2 i) 0) := by
  rw [actual_fir_regressor_cons,actual_fir_input]
  simp only [inputNext,Fin.init_snoc]
  rw [dotProduct_comm]

theorem initial_history_coordinate_bound (q : ℕ) (s : ClosedState 0 q) (M : ℝ)
    (hM : ∀ i : Fin q, |s.2.2 i| ≤ M) :
    coordinateAbs (Fin.snoc (fun i : Fin q => s.2.2 i) 0) ≤ q*M := by
  simp only [coordinateAbs,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,abs_zero,add_zero]
  exact (Finset.sum_le_sum (fun i _ => hM i)).trans_eq (by simp)

theorem input_next_norm_bound {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (θ x : Vec (q+1)) (r U κ : ℝ) (hU : |(θ 0)⁻¹| ≤ U)
    (hcon : ∀ z : Vec (q+1), companionNorm b hB (inputCompanion θ z) ≤ κ*companionNorm b hB z) :
    companionNorm b hB (inputNext θ r x) ≤
      κ*companionNorm b hB x+(U*companionNorm b hB (Pi.single 0 1))*|r| := by
  rw [input_next_affine]
  exact (map_add_le_add (companionNorm b hB) _ _).trans
    (add_le_add (hcon x) (by
      rw [map_smul_eq_mul,Real.norm_eq_abs,div_eq_mul_inv,abs_mul]
      have hh := mul_le_mul_of_nonneg_right hU (apply_nonneg (companionNorm b hB) (Pi.single 0 1))
      nlinarith [mul_le_mul_of_nonneg_left hh (abs_nonneg r)]))

theorem actual_fir_input_envelope {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (δ U κ : ℝ) (hU : 0 ≤ U) (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (hlocal : ∀ θ : Vec (q+1), ‖WithLp.toLp 2 (θ-b)‖ ≤ δ →
      |(θ 0)⁻¹| ≤ U ∧ ∀ z : Vec (q+1), companionNorm b hB (inputCompanion θ z) ≤ κ*companionNorm b hB z)
    (truth : Vec (0+(q+1))) (s₀ : ClosedState 0 q) (r w : ℕ → ℝ) (Y : ℝ) (hY : 0 ≤ Y)
    (hr : ∀ n, |r n| ≤ Y) (n : ℕ)
    (hθ : ∀ j ≤ n, ‖WithLp.toLp 2 (firActualParameter q (closedRun 0 q truth s₀ r w j)-b)‖ ≤ δ) :
    companionNorm b hB (firActualRegressor q (closedRun 0 q truth s₀ r w n) (r n)) ≤
      κ^(n+1)*companionNorm b hB (Fin.snoc (fun i : Fin q => s₀.2.2 i) 0)+
        (U*companionNorm b hB (Pi.single 0 1))*Y/(1-κ) := by
  let D : ℝ := U*companionNorm b hB (Pi.single 0 1)
  have hD : 0 ≤ D := mul_nonneg hU (apply_nonneg _ _)
  have hden : 0 < 1-κ := sub_pos.mpr hκ1
  have he : κ*(D*Y/(1-κ))+D*Y=D*Y/(1-κ) := by field_simp;ring
  have hforce : D*Y ≤ D*Y/(1-κ) := (le_div_iff₀ hden).mpr
    (by nlinarith [mul_nonneg hκ (mul_nonneg hD hY)])
  induction n with
  | zero =>
    rw [closedRun,actual_fir_initial_recursion]
    have hl := hlocal _ (by simpa only [closedRun] using hθ 0 le_rfl)
    have hh := input_next_norm_bound b hB (firActualParameter q s₀) (Fin.snoc (fun i : Fin q => s₀.2.2 i) 0) (r 0) U κ hl.1 hl.2
    simp only [zero_add,pow_one]
    exact hh.trans (add_le_add_left ((mul_le_mul_of_nonneg_left (hr 0) hD).trans hforce) _)
  | succ n ih =>
    have hl := hlocal _ (hθ (n+1) le_rfl)
    have hp := ih (fun j hj => hθ j (hj.trans (Nat.le_succ n)))
    change companionNorm b hB (firActualRegressor q (closedStep 0 q truth (closedRun 0 q truth s₀ r w n) (r n) (w n)) (r (n+1))) ≤ _
    rw [actual_fir_regressor_recursion]
    have hh := input_next_norm_bound b hB (firActualParameter q (closedRun 0 q truth s₀ r w (n+1))) (firActualRegressor q (closedRun 0 q truth s₀ r w n) (r n)) (r (n+1)) U κ hl.1 hl.2
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hp hκ) (mul_le_mul_of_nonneg_left (hr (n+1)) hD)
    apply hh.trans
    apply hsum.trans_eq
    change κ*(κ^(n+1)*companionNorm b hB (Fin.snoc (fun i : Fin q => s₀.2.2 i) 0)+D*Y/(1-κ))+D*Y=
      κ^(n+1+1)*companionNorm b hB (Fin.snoc (fun i : Fin q => s₀.2.2 i) 0)+D*Y/(1-κ)
    rw [mul_add,add_assoc,he,pow_succ κ (n+1)]
    ring

end Paper002.Moment
