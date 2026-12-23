import LegacyPaper002.FirInputBound
import LegacyPaper002.FrozenExchange

set_option autoImplicit false
open Matrix Polynomial
namespace Paper002.Moment

theorem dot_product_abs_le_euclidean {d : ℕ} (x y : Vec d) :
    |x ⬝ᵥy| ≤ ‖WithLp.toLp 2 x‖*‖WithLp.toLp 2 y‖ := by
  have hh := abs_real_inner_le_norm (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  simpa only [EuclideanSpace.inner_toLp_toLp,star_trivial,mul_comm] using hh

theorem actual_fir_dot (q : ℕ) (s : ClosedState 0 q) (r : ℝ) (v : Vec (0+(q+1))) :
    closedPhi 0 q s r ⬝ᵥv=firActualRegressor q s r ⬝ᵥ(fun i => v (Fin.natAdd 0 i)) := by
  simp only [dotProduct,Fin.sum_univ_add,Fin.sum_univ_zero,zero_add,firActualRegressor]

theorem actual_fir_error_bound (q : ℕ) (s : ClosedState 0 q) (r : ℝ)
    (b : Vec (0+(q+1))) (δ : ℝ) (hgain : firActualParameter q s 0 ≠ 0)
    (hθ : ‖WithLp.toLp 2 (firActualParameter q s-(fun i => b (Fin.natAdd 0 i)))‖ ≤ δ) :
    |closedPhi 0 q s r ⬝ᵥb-r| ≤ δ*‖WithLp.toLp 2 (firActualRegressor q s r)‖ := by
  have hce := closed_ce 0 q s r hgain
  rw [actual_fir_dot] at hce
  have hre : closedPhi 0 q s r ⬝ᵥb-r=
      firActualRegressor q s r ⬝ᵥ((fun i => b (Fin.natAdd 0 i))-firActualParameter q s) := by
    rw [actual_fir_dot,dotProduct_sub]
    exact congrArg (fun z : ℝ => firActualRegressor q s r ⬝ᵥ(fun i => b (Fin.natAdd 0 i))-z) hce.symm
  rw [hre]
  have hh := dot_product_abs_le_euclidean (firActualRegressor q s r)
    ((fun i => b (Fin.natAdd 0 i))-firActualParameter q s)
  have hn : ‖WithLp.toLp 2 ((fun i => b (Fin.natAdd 0 i))-firActualParameter q s)‖=
      ‖WithLp.toLp 2 (firActualParameter q s-(fun i => b (Fin.natAdd 0 i)))‖ := by
    rw [WithLp.toLp_sub,WithLp.toLp_sub,norm_sub_rev]
  rw [hn] at hh
  exact hh.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hθ (norm_nonneg _))

theorem fir_physical_input_envelope {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (δ C U κ : ℝ) (hC : 0 ≤ C) (hU : 0 ≤ U) (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (hup : ∀ x : Vec (q+1), companionNorm b hB x ≤ C*coordinateAbs x)
    (hlocal : ∀ θ : Vec (q+1), ‖WithLp.toLp 2 (θ-b)‖ ≤ δ →
      |(θ 0)⁻¹| ≤ U ∧ ∀ z : Vec (q+1), companionNorm b hB (inputCompanion θ z) ≤ κ*companionNorm b hB z)
    (truth : Vec (0+(q+1))) (s₀ : ClosedState 0 q) (r w : ℕ → ℝ) (M Y : ℝ)
    (hM : 0 ≤ M) (hY : 0 ≤ Y) (hr : ∀ n, |r n| ≤ Y)
    (hhistory : ∀ i : Fin q, |s₀.2.2 i| ≤ M) (n : ℕ)
    (hθ : ∀ j ≤ n, ‖WithLp.toLp 2 (firActualParameter q (closedRun 0 q truth s₀ r w j)-b)‖ ≤ δ) :
    |closedInput 0 q (closedRun 0 q truth s₀ r w n) (r n)|+
        ‖WithLp.toLp 2 (firActualRegressor q (closedRun 0 q truth s₀ r w n) (r n))‖ ≤
      (2*C*q)*κ^n*M+(2*U*companionNorm b hB (Pi.single 0 1)/(1-κ))*Y := by
  have he := actual_fir_input_envelope b hB δ U κ hU hκ hκ1 hlocal truth s₀ r w Y hY hr n hθ
  have hhist := (hup _).trans (mul_le_mul_of_nonneg_left (initial_history_coordinate_bound q s₀ M hhistory) hC)
  have hp : κ^(n+1) ≤ κ^n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hκ _) hκ1.le
  have hn := (euclidean_norm_le_coordinate_abs _).trans (companion_norm_lower b hB
    (firActualRegressor q (closedRun 0 q truth s₀ r w n) (r n)))
  have hu : |closedInput 0 q (closedRun 0 q truth s₀ r w n) (r n)| ≤
      ‖WithLp.toLp 2 (firActualRegressor q (closedRun 0 q truth s₀ r w n) (r n))‖ := by
    have hc := euclidean_coordinate_abs_le (firActualRegressor q (closedRun 0 q truth s₀ r w n) (r n)) 0
    simpa only [actual_fir_regressor_cons,Fin.cons_zero] using hc
  have hconst : 0 ≤ C*(q:ℝ)*M := by positivity
  have hbnd := he.trans (add_le_add_right
    ((mul_le_mul_of_nonneg_left hhist (pow_nonneg hκ (n+1))).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hp hconst)) _)
  simp only [div_eq_mul_inv] at hbnd ⊢
  nlinarith

end Paper002.Moment
