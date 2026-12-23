import LegacyPaper002.GuoGlobal
import LegacyPaper002.NoiseReplacement

set_option autoImplicit false
open Matrix Filter Asymptotics MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace Paper002.LiteratureGuo

-- Local schema audit: LegacyPaper002/GuoGlobal.lean:275-297.
-- This certifies a normalization mismatch in the old formal interface.
-- It does not negate the manuscript theorem or its regularized logarithm.

theorem information_zero_regressors {d : ℕ} (S : Mat d) (n : ℕ) :
    information S (fun _ => (0 : Vec d)) n = S := by
  have hz : vecMulVec (0 : Vec d) (0 : Vec d) = 0 := by ext i j; simp [vecMulVec]
  simp only [information, hz, Finset.sum_const_zero, add_zero]

theorem estimates_zero_regressors {d : ℕ} (S : Mat d) (y : ℕ → ℝ)
    (initial : Vec d) (n : ℕ) :
    estimates S (fun _ => (0 : Vec d)) y initial n = initial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [estimates, update, ih]

theorem regressor_energy_zero_regressors {d : ℕ} (n : ℕ) :
    regressorEnergy (fun _ => (0 : Vec d)) n = 1 := by
  simp [regressorEnergy, coordinateSquare]

theorem zero_regressor_error_energy (y : ℕ → ℝ) (n : ℕ) :
    energy (information (1 : Mat 1) (fun _ => (0 : Vec 1)) (n+1))
      (estimates (1 : Mat 1) (fun _ => (0 : Vec 1)) y 0 (n+1) - (fun _ => (1 : ℝ))) = 1 := by
  rw [information_zero_regressors, estimates_zero_regressors]
  simp [energy, dotProduct]

theorem zero_regressor_guo_energy_rate_fails (y : ℕ → ℝ) :
    ¬ ((fun n => energy (information (1 : Mat 1) (fun _ => (0 : Vec 1)) (n+1))
      (estimates (1 : Mat 1) (fun _ => (0 : Vec 1)) y 0 (n+1) - (fun _ => (1 : ℝ))))
      =O[atTop] (fun n => Real.log (regressorEnergy (fun _ => (0 : Vec 1)) (n+1)))) := by
  simp only [zero_regressor_error_energy, regressor_energy_zero_regressors, Real.log_one]
  rw [isBigO_const_const_iff]
  norm_num


theorem original_guo_schema_is_false : ¬ Moment.GuoGlobal.Guo95OriginalCorollary31.{0} := by
  intro hguo
  let μ := signPathMeasure 1
  letI : IsProbabilityMeasure μ := sign_path_probability 1
  let w : ℕ → (ℕ → ℝ) → ℝ := fun n ξ => ξ n
  let F := signFiltration
  obtain ⟨hi, hi2, hi4, hm, hv, hh⟩ := fair_noise_conditions μ w
    (fun n => measurable_pi_apply n) (sign_path_independent 1) 1 (sign_path_law 1)
  have hwm (n : ℕ) : Measurable[F (n+1)] (w n) :=
    full_reference_innovation_measurable (fun _ _ => 0) w
      (fun _ => measurable_const) (fun n => measurable_pi_apply n) n
  have hvar (n : ℕ) : positiveConditionalMoment (F n) μ
      (fun ξ => ENNReal.ofReal (w n ξ ^ 2)) =ᵐ[μ] fun _ => ENNReal.ofReal ((1:ℝ)^2) := by
    have he := sign_path_positive_moment (F n) (F.le n) 1 2 n
    simpa only [w, Real.rpow_two, sq_abs, abs_one] using he
  have hhigher : ∀ᵐ ξ ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^(4:ℝ))) ξ
        ≤ ENNReal.ofReal K := by
    have hmom (n : ℕ) := sign_path_positive_moment (F n) (F.le n) 1 4 n
    filter_upwards [ae_all_iff.mpr hmom] with ξ hξ
    refine ⟨1, zero_le_one, fun n => ?_⟩
    simpa only [w, abs_one, Real.one_rpow] using (hξ n).le
  have hresult := hguo 1 (ℕ → ℝ) μ F (fun _ _ => (0 : Vec 1)) w
    (fun _ => 1) 1 4 (by norm_num) (by norm_num) (by norm_num)
    (fun _ => measurable_const) hwm hm hvar hhigher
  obtain ⟨ξ, hξ⟩ := hresult.exists
  exact zero_regressor_guo_energy_rate_fails (w · ξ) (by simpa only [zero_dotProduct,zero_add] using hξ.2)

end Paper002.LiteratureGuo


