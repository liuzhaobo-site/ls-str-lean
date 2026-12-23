import Paper.StableScoreMoment
import LegacyPaper002.PredictableMoment

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.AuxiliaryScore

theorem square_half_power (x p : ℝ) : (x^2)^(p/2)=|x|^p := by
  rw [←sq_abs,←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg x)]
  congr 1
  ring

theorem unit_reference_score_power_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    (c : ℕ → Ω → ℝ) (hc : ∀ j, Measurable[fil 0] (c j))
    (hbudget : ∀ n ω, ∑ j ∈ Finset.range n, c j ω^2 ≤ 1)
    (w : ℕ → Ω → ℝ) (hw : ∀ j, Measurable[fil (j+1)] (w j))
    (hmean : ∀ j, μ[w j | fil j] =ᵐ[μ] fun _ => 0)
    (p v K : ℝ) (hp : 2<p) (hv : 0≤v) (hK : 0≤K)
    (hsecond : ∀ j, positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (w j ω^2)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal v)
    (hhigh : ∀ j, positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (|w j ω|^p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal K) (N : ℕ) :
    positiveConditionalMoment (fil 0) μ
      (fun ω => ENNReal.ofReal (|∑ j ∈ Finset.range N, c j ω*w j ω|^p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal (maximalConstant p v K) := by
  have hcunit (j : ℕ) (ω : Ω) : |c j ω|≤1 := by
    have he := (Finset.single_le_sum (fun i (_ : i ∈ Finset.range (j+1)) => sq_nonneg (c i ω))
      (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans (hbudget (j+1) ω)
    nlinarith [sq_abs (c j ω),abs_nonneg (c j ω)]
  have hcF (j : ℕ) : Measurable[fil j] (c j) := (hc j).mono (fil.mono (Nat.zero_le _)) le_rfl
  let D : ℕ → Ω → ℝ := fun j ω => c j ω*w j ω
  let f := differenceSum D
  have hD (j : ℕ) : Measurable[fil (j+1)] (D j) :=
    ((hcF j).mono (fil.mono (Nat.le_succ j)) le_rfl).mul (hw j)
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ)≤p)
  have hwI (j : ℕ) : Integrable (w j) μ :=
    (memLp_of_positive_power_bound (fil j) μ (fil.le j) (w j)
      ((hw j).mono (fil.le (j+1)) le_rfl) p K (by linarith) (hhigh j)).integrable hp1
  have hDI (j : ℕ) := GramCov.PredictableClock.bounded_predictable_noise_mean (fil j) μ (fil.le j)
    (c j) (w j) (hcF j) (hwI j) (hmean j) 1 (by intro ω; simpa only [Real.norm_eq_abs] using hcunit j ω)
  have hf : Martingale f fil μ := difference_martingale fil D (fun j => (hD j).stronglyMeasurable)
    (fun j => (hDI j).1) (fun j => (hDI j).2)
  have hinc (j : ℕ) : increment f j=D j := funext (difference_sum_increment D j)
  have h2 (j : ℕ) : positiveConditionalMoment (fil j) μ
      (fun ω => ENNReal.ofReal (increment f j ω^2)) ≤ᵐ[μ] fun ω => ENNReal.ofReal (v*c j ω^2) := by
    have he := GramCov.PredictableClock.predictable_product_power_bound (fil j) μ (fil.le j)
      (c j) (w j) (hcF j) ((hw j).mono (fil.le (j+1)) le_rfl) 2 v
      (by simpa only [Real.rpow_two,sq_abs] using hsecond j)
    simpa only [hinc,D,Real.rpow_two,sq_abs] using he
  have hP (j : ℕ) : positiveConditionalMoment (fil j) μ
      (fun ω => ENNReal.ofReal (|increment f j ω|^p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (K*(c j ω^2)^(p/2)) := by
    have he := GramCov.PredictableClock.predictable_product_power_bound (fil j) μ (fil.le j)
      (c j) (w j) (hcF j) ((hw j).mono (fil.le (j+1)) le_rfl) p K (hhigh j)
    simpa only [hinc,D,square_half_power] using he
  have hpure := unit_budget_conditional_moment hp hf (by intro ω; simp [f,differenceSum])
    (fun j ω => c j ω^2) (fun j => ((hc j).mono (fil.le 0) le_rfl).pow_const 2)
    (fun _ _ => sq_nonneg _) hbudget v K hv hK h2 hP
  have hmono := positive_moment_mono (fil 0) μ (fil.le 0)
    (fun ω => ENNReal.ofReal (|f N ω|^p)) (fun ω => ⨆ n : ℕ, ENNReal.ofReal (|f n ω|^p))
    ((continuous_abs.measurable.comp (((hf.stronglyMeasurable N).measurable).mono (fil.le N) le_rfl)).pow_const p).ennreal_ofReal
    (Measurable.iSup fun n => ((continuous_abs.measurable.comp (((hf.stronglyMeasurable n).measurable).mono (fil.le n) le_rfl)).pow_const p).ennreal_ofReal)
    (ae_of_all μ fun ω => le_iSup (fun n : ℕ => ENNReal.ofReal (|f n ω|^p)) N)
  simpa only [f,differenceSum,D] using hmono.trans hpure


theorem truncated_nonnegative_sum_le (a : ℕ → ℝ) (ha : ∀ j,0≤a j) (n N : ℕ) :
    (∑ j ∈ Finset.range n, if j<N then a j else 0) ≤ ∑ j ∈ Finset.range N,a j := by
  classical
  rw [←Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  · intro j _ _
    exact ha j

theorem normalized_finite_reference_budget (N : ℕ) (c : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n,
      (if j<N then (‖WithLp.toLp 2 (fun i : Fin N => c i.val)‖)⁻¹*c j else 0)^2) ≤ 1 := by
  let R := ‖WithLp.toLp 2 (fun i : Fin N => c i.val)‖
  have he : (∑ j ∈ Finset.range N,c j^2)=R^2 := by
    dsimp only [R]
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs,sq_abs,PiLp.toLp_apply] using
      (Fin.sum_univ_eq_sum_range (fun j : ℕ => c j^2) N).symm
  calc
    _ = ∑ j ∈ Finset.range n, if j<N then (R⁻¹*c j)^2 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp [R]
    _ ≤ ∑ j ∈ Finset.range N,(R⁻¹*c j)^2 :=
      truncated_nonnegative_sum_le (fun j => (R⁻¹*c j)^2) (fun _ => sq_nonneg _) n N
    _ = R⁻¹^2*R^2 := by simp_rw [mul_pow]; rw [←Finset.mul_sum,he]
    _ ≤ 1 := by
      by_cases hz : R=0
      · simp [hz]
      · rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hz)]

theorem reference_score_power_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    (c : ℕ → Ω → ℝ) (hc : ∀ j, Measurable[fil 0] (c j))
    (w : ℕ → Ω → ℝ) (hw : ∀ j, Measurable[fil (j+1)] (w j))
    (hmean : ∀ j, μ[w j | fil j] =ᵐ[μ] fun _ => 0)
    (p v K : ℝ) (hp : 2<p) (hv : 0≤v) (hK : 0≤K)
    (hsecond : ∀ j, positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (w j ω^2)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal v)
    (hhigh : ∀ j, positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (|w j ω|^p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal K) (N : ℕ) :
    positiveConditionalMoment (fil 0) μ
      (fun ω => ENNReal.ofReal (|∑ j ∈ Finset.range N, c j ω*w j ω|^p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (maximalConstant p v K*(∑ j ∈ Finset.range N,c j ω^2)^(p/2)) := by
  let R := fun ω => ‖WithLp.toLp 2 (fun i : Fin N => c i.val ω)‖
  let u : ℕ → Ω → ℝ := fun j ω => if j<N then (R ω)⁻¹*c j ω else 0
  have hR : Measurable[fil 0] R := by
    letI : MeasurableSpace Ω := fil 0
    exact euclidean_norm_measurable _ (measurable_pi_lambda _ fun i => hc i.val)
  have hu (j : ℕ) : Measurable[fil 0] (u j) := by
    letI : MeasurableSpace Ω := fil 0
    dsimp only [u]
    split_ifs
    · exact hR.inv.mul (hc j)
    · exact measurable_const
  have hpure := unit_reference_score_power_moment μ fil u hu
    (fun n ω => normalized_finite_reference_budget N (fun j => c j ω) n)
    w hw hmean p v K hp hv hK hsecond hhigh N
  let X := fun ω => ∑ j ∈ Finset.range N,u j ω*w j ω
  have hX : Measurable X := Finset.measurable_sum _ fun j _ =>
    ((hu j).mono (fil.le 0) le_rfl).mul ((hw j).mono (fil.le (j+1)) le_rfl)
  have hscaled := initial_scale_power_bound (fil 0) μ (fil.le 0) R X hR (fun _ => norm_nonneg _)
    hX p _ hpure
  have hid (ω : Ω) : R ω*X ω = ∑ j ∈ Finset.range N,c j ω*w j ω := by
    dsimp only [X]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjN := Finset.mem_range.mp hj
    have ht := (unit_projection_normalization (fun i : Fin N => c i.val ω)).2 ⟨j,hjN⟩
    dsimp only [u]
    rw [if_pos hjN]
    dsimp only at ht
    change R ω*((R ω)⁻¹*c j ω)=c j ω at ht
    rw [←mul_assoc,ht]
  have hpow (ω : Ω) : R ω^p=(∑ j ∈ Finset.range N,c j ω^2)^(p/2) := by
    calc
      _ = |R ω|^p := by rw [abs_of_nonneg (norm_nonneg _)]
      _ = (R ω^2)^(p/2) := (square_half_power (R ω) p).symm
      _ = _ := ?_
    congr 1
    dsimp only [R]
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs,sq_abs,PiLp.toLp_apply] using
      (Fin.sum_univ_eq_sum_range (fun j : ℕ => c j ω^2) N)
  simp_rw [hid,hpow] at hscaled
  exact hscaled

end GramCov.AuxiliaryScore
