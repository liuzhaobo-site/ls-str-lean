import LegacyPaper002.GuoGlobal

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder BigOperators
namespace Paper002.Moment.GrowthRLS
open FirStoppedScore GuoGlobal

noncomputable def inverseTraceIncrement {d : ℕ} (A : Mat d) (φ : ℕ → Vec d) (n : ℕ) : ℝ :=
  coordinateSquare ((information A φ n)⁻¹*ᵥφ n)/(1+leverage (information A φ n) (φ n))

theorem inverse_trace_increment_nonnegative {d : ℕ} (A : Mat d) (φ : ℕ → Vec d)
    (hA : A.PosDef) (n : ℕ) : 0 ≤ inverseTraceIncrement A φ n := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (denominator_positive _ _ (information_positive_all A φ hA n)).le

theorem inverse_trace_increment_summable {d : ℕ} (A : Mat d) (φ : ℕ → Vec d)
    (hA : A.PosDef) : Summable (inverseTraceIncrement A φ) := by
  exact summable_of_sum_range_le (inverse_trace_increment_nonnegative A φ hA)
    (fun n => inverse_gain_square_sum A φ hA n)

theorem inverse_trace_increment_exact {d : ℕ} (A : Mat d) (φ : ℕ → Vec d)
    (hA : A.PosDef) (n : ℕ) : inverseTraceIncrement A φ n =
      Matrix.trace ((information A φ n)⁻¹)-Matrix.trace ((information A φ (n+1))⁻¹) := by
  classical
  let S := information A φ n
  have hS : S.PosDef := information_positive_all A φ hA n
  have hp (i : Fin d) : φ n ⬝ᵥ (S⁻¹*ᵥPi.single i 1)=(S⁻¹*ᵥφ n) i := by
    rw [symmetric_action S⁻¹ _ _ hS.inv,single_one_dotProduct]
  calc
    _ = ∑ i : Fin d,(φ n ⬝ᵥ (S⁻¹*ᵥPi.single i 1))^2/(1+leverage S (φ n)) := by
      simp only [hp,←Finset.sum_div]
      rfl
    _ = ∑ i : Fin d,((Pi.single i 1) ⬝ᵥ(S⁻¹*ᵥPi.single i 1)-
        (Pi.single i 1) ⬝ᵥ((informationNext S (φ n))⁻¹*ᵥPi.single i 1)) :=
      Finset.sum_congr rfl fun i _ => inverse_bias_potential_step S (φ n) (Pi.single i 1) hS
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      simp only [Matrix.trace,Matrix.diag,single_one_dotProduct,mulVec_single_one]
      rw [information_successor]
      rfl

theorem leverage_below_trace_increment {d : ℕ} (A : Mat d) (φ : ℕ → Vec d)
    (hA : A.PosDef) (n : ℕ) :
    leverage (information A φ n) (φ n) ≤ 1+inverseTraceIncrement A φ n*coordinateSquare (φ n) := by
  let h := leverage (information A φ n) (φ n)
  have h0 : 0≤h := leverage_nonnegative _ _ (information_positive_all A φ hA n)
  have hd : 0<1+h := by linarith
  have hc := dot_product_abs_le_euclidean (φ n) ((information A φ n)⁻¹*ᵥφ n)
  have hc2 := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs,mul_pow,←coordinate_square_euclidean,←coordinate_square_euclidean] at hc2
  change h^2≤coordinateSquare (φ n)*coordinateSquare ((information A φ n)⁻¹*ᵥφ n) at hc2
  change h≤1+coordinateSquare ((information A φ n)⁻¹*ᵥφ n)/(1+h)*coordinateSquare (φ n)
  apply (mul_le_mul_iff_of_pos_right hd).1
  have heq : (1+coordinateSquare ((information A φ n)⁻¹*ᵥφ n)/(1+h)*coordinateSquare (φ n))*(1+h)=
      1+h+coordinateSquare ((information A φ n)⁻¹*ᵥφ n)*coordinateSquare (φ n) := by
    field_simp
    <;> ring
  rw [heq]
  nlinarith

theorem residual_square_from_weighted {d : ℕ} (A : Mat d) (φ : ℕ → Vec d)
    (hA : A.PosDef) (ε : ℕ → ℝ) (n : ℕ) :
    ε n^2≤(ε n^2/(1+leverage (information A φ n) (φ n)))*
      (2+inverseTraceIncrement A φ n*coordinateSquare (φ n)) := by
  have hd := denominator_positive (information A φ n) (φ n) (information_positive_all A φ hA n)
  have hh := leverage_below_trace_increment A φ hA n
  have hm := mul_le_mul_of_nonneg_left (show 1+leverage (information A φ n) (φ n)≤
      2+inverseTraceIncrement A φ n*coordinateSquare (φ n) by linarith)
    (div_nonneg (sq_nonneg (ε n)) hd.le)
  simpa only [div_mul_cancel₀ _ hd.ne'] using hm

end Paper002.Moment.GrowthRLS
