import LegacyPaper002.TerminalMoment
import LegacyPaper002.PositiveMomentTools

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
namespace Paper002.Moment
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

theorem martingale_restrict_initial [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    (hf : Martingale f F μ) (S : Set Ω) (hS : MeasurableSet[F 0] S) :
    Martingale f F (μ.restrict S) := by
  refine ⟨hf.adapted, ?_⟩
  intro i j hij
  exact (condExp_restrict_ae_eq_restrict (F.le i) (F.mono (Nat.zero_le i) _ hS) (hf.integrable j)).trans
    (ae_restrict_of_ae (hf.condExp_ae_eq hij))

theorem martingale_initial_multiplier [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    (hf : Martingale f F μ) (c : Ω → ℝ) (hc : Measurable[F 0] c)
    (hbound : ∃ K : ℝ, ∀ ω, ‖c ω‖ ≤ K) :
    Martingale (fun n ω => c ω * f n ω) F μ := by
  have hcF (n : ℕ) : Measurable[F n] c := hc.mono (F.mono (Nat.zero_le n)) le_rfl
  have hcM : Measurable c := hc.mono (F.le 0) le_rfl
  have hi (n : ℕ) : Integrable (fun ω => c ω * f n ω) μ :=
    (hf.integrable n).bdd_mul hcM.aestronglyMeasurable hbound
  refine ⟨fun n => (hcF n).stronglyMeasurable.mul (hf.adapted n), ?_⟩
  intro i j hij
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (hcF i).stronglyMeasurable (hi j)
    (hf.integrable j), hf.condExp_ae_eq hij] with ω he hf
  simpa only [Pi.mul_apply, hf] using he

theorem unit_budget_conditional_moment [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 2 < p) (hf : Martingale f F μ) (hzero : ∀ ω, f 0 ω = 0)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Measurable (b n)) (hb0 : ∀ n ω, 0 ≤ b n ω)
    (hbudget : ∀ N ω, ∑ n ∈ Finset.range N, b n ω ≤ 1)
    (C₂ Cₛ : ℝ) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hsecond : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (increment f n ω ^ 2)) ≤ᵐ[μ] fun ω => ENNReal.ofReal (C₂ * b n ω))
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|increment f n ω| ^ p)) ≤ᵐ[μ] fun ω => ENNReal.ofReal (Cₛ * b n ω ^ (p / 2))) :
    positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ, ENNReal.ofReal (|f n ω| ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal (maximalConstant p C₂ Cₛ) := by
  have hmeas (n : ℕ) : Measurable (f n) := (hf.stronglyMeasurable n).measurable.mono (F.le n) le_rfl
  have hd (n : ℕ) : Measurable (increment f n) := (hmeas (n + 1)).sub (hmeas n)
  have hX : Measurable (fun ω => ⨆ n : ℕ, ENNReal.ofReal (|f n ω| ^ p)) :=
    Measurable.iSup (fun n => ((continuous_abs.measurable.comp (hmeas n)).pow_const p).ennreal_ofReal)
  apply positive_moment_le_of_integrals (F 0) μ (F.le 0) _ _ hX measurable_const
  intro S hS
  have hs2 (n : ℕ) : positiveConditionalMoment (F n) (μ.restrict S)
      (fun ω => ENNReal.ofReal (increment f n ω ^ 2)) ≤ᵐ[μ.restrict S]
      fun ω => ENNReal.ofReal (C₂ * b n ω) := by
    filter_upwards [positive_moment_restrict (F n) μ (F.le n) _ ((hd n).pow_const 2).ennreal_ofReal
      S (F.mono (Nat.zero_le n) _ hS), ae_restrict_of_ae (hsecond n)] with ω he hb
    exact he.le.trans hb
  have hsp (n : ℕ) : positiveConditionalMoment (F n) (μ.restrict S)
      (fun ω => ENNReal.ofReal (|increment f n ω| ^ p)) ≤ᵐ[μ.restrict S]
      fun ω => ENNReal.ofReal (Cₛ * b n ω ^ (p / 2)) := by
    filter_upwards [positive_moment_restrict (F n) μ (F.le n) _
      ((continuous_abs.measurable.comp (hd n)).pow_const p).ennreal_ofReal
      S (F.mono (Nat.zero_le n) _ hS), ae_restrict_of_ae (hhigh n)] with ω he hb
    exact he.le.trans hb
  have h := unit_budget_infinite_moment hp (martingale_restrict_initial hf S hS) hzero
    b hb hb0 hbudget C₂ Cₛ hC₂ hCₛ hs2 hsp
  simpa only [lintegral_const, Measure.restrict_apply_univ] using h

theorem positive_increment_power_multiplier [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    (hf : Martingale f F μ) (c : Ω → ℝ) (hc : Measurable[F 0] c) (hc0 : ∀ ω, 0 ≤ c ω)
    (r : ℝ) (n : ℕ) :
    positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|increment (fun k ω => c ω * f k ω) n ω| ^ r)) =ᵐ[μ]
      fun ω => ENNReal.ofReal (c ω ^ r) *
        positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (|increment f n ω| ^ r)) ω := by
  have hd : Measurable (increment f n) :=
    ((hf.stronglyMeasurable (n + 1)).measurable.mono (F.le (n + 1)) le_rfl).sub
      ((hf.stronglyMeasurable n).measurable.mono (F.le n) le_rfl)
  have he : (fun ω => ENNReal.ofReal (|increment (fun k ω => c ω * f k ω) n ω| ^ r)) =
      (fun ω => ENNReal.ofReal (c ω ^ r) * ENNReal.ofReal (|increment f n ω| ^ r)) := by
    funext ω
    have hd : increment (fun k ω => c ω * f k ω) n ω = c ω * increment f n ω := by dsimp [increment]; ring
    rw [hd, abs_mul, abs_of_nonneg (hc0 ω), Real.mul_rpow (hc0 ω) (abs_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg (hc0 ω) _)]
  rw [he]
  exact positive_moment_pullout (F n) μ (F.le n) _ _
    ((continuous_abs.measurable.comp hd).pow_const r).ennreal_ofReal
    (((hc.mono (F.mono (Nat.zero_le n)) le_rfl).pow_const r).ennreal_ofReal)

omit mΩ in
theorem supremum_power_multiplier (f : ℕ → Ω → ℝ) (c : Ω → ℝ) (hc0 : ∀ ω, 0 ≤ c ω)
    (r : ℝ) (ω : Ω) :
    (⨆ n : ℕ, ENNReal.ofReal (|c ω * f n ω| ^ r)) =
      ENNReal.ofReal (c ω ^ r) * ⨆ n : ℕ, ENNReal.ofReal (|f n ω| ^ r) := by
  rw [ENNReal.mul_iSup]
  congr 1
  funext n
  rw [abs_mul, abs_of_nonneg (hc0 ω), Real.mul_rpow (hc0 ω) (abs_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg (hc0 ω) _)]

theorem positive_supremum_power_multiplier [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    (hf : Martingale f F μ) (c : Ω → ℝ) (hc : Measurable[F 0] c) (hc0 : ∀ ω, 0 ≤ c ω)
    (r : ℝ) :
    positiveConditionalMoment (F 0) μ
      (fun ω => ⨆ n : ℕ, ENNReal.ofReal (|c ω * f n ω| ^ r)) =ᵐ[μ]
      fun ω => ENNReal.ofReal (c ω ^ r) *
        positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ, ENNReal.ofReal (|f n ω| ^ r)) ω := by
  have he : (fun ω => ⨆ n : ℕ, ENNReal.ofReal (|c ω * f n ω| ^ r)) =
      (fun ω => ENNReal.ofReal (c ω ^ r) * ⨆ n : ℕ, ENNReal.ofReal (|f n ω| ^ r)) :=
    funext (supremum_power_multiplier f c hc0 r)
  rw [he]
  apply positive_moment_pullout (F 0) μ (F.le 0)
  · apply Measurable.iSup
    intro n
    exact ((continuous_abs.measurable.comp ((hf.stronglyMeasurable n).measurable.mono (F.le n) le_rfl)).pow_const r).ennreal_ofReal
  · exact (hc.pow_const r).ennreal_ofReal

theorem scaled_budget_power (c b p : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    (c ^ (2 : ℕ) * b) ^ (p / 2) = c ^ p * b ^ (p / 2) := by
  rw [Real.mul_rpow (sq_nonneg c) hb, ← Real.rpow_natCast,
    ← Real.rpow_mul hc]
  have he : (2 : ℝ) * (p / 2) = p := by ring
  norm_num only [Nat.cast_ofNat]
  rw [he]

theorem normalized_budget_conditional_moment [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 2 < p) (hf : Martingale f F μ) (hzero : ∀ ω, f 0 ω = 0)
    (a : Ω → ℝ) (b : ℕ → Ω → ℝ) (hb : ∀ n, Measurable (b n)) (hb0 : ∀ n ω, 0 ≤ b n ω)
    (hbudget : ∀ N ω, ∑ n ∈ Finset.range N, b n ω ≤ a ω)
    (C₂ Cₛ : ℝ) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hsecond : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (increment f n ω ^ 2)) ≤ᵐ[μ] fun ω => ENNReal.ofReal (C₂ * b n ω))
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|increment f n ω| ^ p)) ≤ᵐ[μ] fun ω => ENNReal.ofReal (Cₛ * b n ω ^ (p / 2)))
    (c : Ω → ℝ) (hc : Measurable[F 0] c) (hc0 : ∀ ω, 0 ≤ c ω)
    (hcB : ∃ K : ℝ, ∀ ω, ‖c ω‖ ≤ K) (hunit : ∀ ω, c ω ^ 2 * a ω ≤ 1) :
    (fun ω => ENNReal.ofReal (c ω ^ p) *
      positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ, ENNReal.ofReal (|f n ω| ^ p)) ω) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal (maximalConstant p C₂ Cₛ) := by
  let g : ℕ → Ω → ℝ := fun n ω => c ω * f n ω
  let B : ℕ → Ω → ℝ := fun n ω => c ω ^ 2 * b n ω
  have hG := martingale_initial_multiplier hf c hc hcB
  have hB (n : ℕ) : Measurable (B n) := ((hc.mono (F.le 0) le_rfl).pow_const 2).mul (hb n)
  have hB0 (n : ℕ) (ω : Ω) : 0 ≤ B n ω := mul_nonneg (sq_nonneg _) (hb0 n ω)
  have hsum (N : ℕ) (ω : Ω) : ∑ n ∈ Finset.range N, B n ω ≤ 1 := by
    dsimp [B]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hbudget N ω) (sq_nonneg _)).trans (hunit ω)
  have h2 (n : ℕ) : positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (increment g n ω ^ 2)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (C₂ * B n ω) := by
    have he := positive_increment_power_multiplier hf c hc hc0 2 n
    simp only [Real.rpow_two, sq_abs] at he
    filter_upwards [he, hsecond n] with ω he hs
    change _ ≤ ENNReal.ofReal (C₂ * (c ω ^ 2 * b n ω))
    calc
      _ = ENNReal.ofReal (c ω ^ 2) * positiveConditionalMoment (F n) μ
          (fun ω => ENNReal.ofReal (increment f n ω ^ 2)) ω := he
      _ ≤ ENNReal.ofReal (c ω ^ 2) * ENNReal.ofReal (C₂ * b n ω) := mul_le_mul_left' hs _
      _ = _ := by rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
  have hpG (n : ℕ) : positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|increment g n ω| ^ p)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (Cₛ * B n ω ^ (p / 2)) := by
    filter_upwards [positive_increment_power_multiplier hf c hc hc0 p n, hhigh n] with ω he hs
    change _ ≤ ENNReal.ofReal (Cₛ * (c ω ^ 2 * b n ω) ^ (p / 2))
    calc
      _ = ENNReal.ofReal (c ω ^ p) * positiveConditionalMoment (F n) μ
          (fun ω => ENNReal.ofReal (|increment f n ω| ^ p)) ω := he
      _ ≤ ENNReal.ofReal (c ω ^ p) * ENNReal.ofReal (Cₛ * b n ω ^ (p / 2)) := mul_le_mul_left' hs _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hc0 ω) _), scaled_budget_power _ _ _ (hc0 ω) (hb0 n ω)]
        congr 1; ring
  have h := unit_budget_conditional_moment hp hG (fun ω => by simp [hzero]) B hB hB0 hsum
    C₂ Cₛ hC₂ hCₛ h2 hpG
  filter_upwards [h, positive_supremum_power_multiplier hf c hc hc0 p] with ω hm he
  rw [he] at hm
  exact hm

noncomputable def budgetScale (a : Ω → ℝ) (ε : ℝ) (ω : Ω) : ℝ := (√(a ω + ε))⁻¹

theorem budget_scale_properties (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    0 < (√(A + ε))⁻¹ ∧ ‖(√(A + ε))⁻¹‖ ≤ (√ε)⁻¹ ∧ (√(A + ε))⁻¹ ^ 2 * A ≤ 1 := by
  have hs : 0 < √(A + ε) := Real.sqrt_pos.mpr (by linarith)
  have he : 0 < √ε := Real.sqrt_pos.mpr hε
  refine ⟨inv_pos.mpr hs, ?_, ?_⟩
  · rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    exact (inv_le_inv₀ hs he).mpr (Real.sqrt_le_sqrt (by linarith))
  · have hid : (√(A + ε))⁻¹ ^ 2 * (A + ε) = 1 := by
      rw [inv_pow, Real.sq_sqrt (by linarith : 0 ≤ A + ε), inv_mul_cancel₀ (by linarith : A + ε ≠ 0)]
    nlinarith [mul_nonneg (sq_nonneg ((√(A + ε))⁻¹)) hε.le]

theorem budget_scale_power (A ε p : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    (√(A + ε))⁻¹ ^ p * (A + ε) ^ (p / 2) = 1 := by
  have hs : 0 < A + ε := by linarith
  rw [Real.rpow_div_two_eq_sqrt p hs.le, Real.inv_rpow (Real.sqrt_nonneg _),
    inv_mul_cancel₀ (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hs) p).ne']

theorem conditional_budget_epsilon [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 2 < p) (hf : Martingale f F μ) (hzero : ∀ ω, f 0 ω = 0)
    (a : Ω → ℝ) (ha : Measurable[F 0] a) (b : ℕ → Ω → ℝ) (hb : ∀ n, Measurable (b n)) (hb0 : ∀ n ω, 0 ≤ b n ω)
    (hbudget : ∀ N ω, ∑ n ∈ Finset.range N, b n ω ≤ a ω)
    (C₂ Cₛ : ℝ) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hsecond : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (increment f n ω ^ 2)) ≤ᵐ[μ] fun ω => ENNReal.ofReal (C₂ * b n ω))
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|increment f n ω| ^ p)) ≤ᵐ[μ] fun ω => ENNReal.ofReal (Cₛ * b n ω ^ (p / 2)))
    (ε : ℝ) (hε : 0 < ε) :
    positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ, ENNReal.ofReal (|f n ω| ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (maximalConstant p C₂ Cₛ * (a ω + ε) ^ (p / 2)) := by
  have ha0 (ω : Ω) : 0 ≤ a ω := by simpa only [Finset.range_zero, Finset.sum_empty] using hbudget 0 ω
  let c := budgetScale a ε
  have hc : Measurable[F 0] c := ((ha.add_const ε).sqrt).inv
  have hc0 (ω : Ω) : 0 ≤ c ω := (budget_scale_properties (a ω) ε (ha0 ω) hε).1.le
  have hcB : ∃ K : ℝ, ∀ ω, ‖c ω‖ ≤ K :=
    ⟨(√ε)⁻¹, fun ω => (budget_scale_properties (a ω) ε (ha0 ω) hε).2.1⟩
  have hunit (ω : Ω) : c ω ^ 2 * a ω ≤ 1 := (budget_scale_properties (a ω) ε (ha0 ω) hε).2.2
  have h := normalized_budget_conditional_moment hp hf hzero a b hb hb0 hbudget
    C₂ Cₛ hC₂ hCₛ hsecond hhigh c hc hc0 hcB hunit
  let M := positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ, ENNReal.ofReal (|f n ω| ^ p))
  filter_upwards [h] with ω hω
  let B := (a ω + ε) ^ (p / 2)
  have hB : 0 ≤ B := Real.rpow_nonneg (by linarith [ha0 ω]) _
  have he : B * c ω ^ p = 1 := by
    dsimp [B, c, budgetScale]
    simpa only [mul_comm] using budget_scale_power (a ω) ε p (ha0 ω) hε
  change ENNReal.ofReal (c ω ^ p) * M ω ≤ ENNReal.ofReal (maximalConstant p C₂ Cₛ) at hω
  change M ω ≤ ENNReal.ofReal (maximalConstant p C₂ Cₛ * B)
  calc
    M ω = ENNReal.ofReal B * (ENNReal.ofReal (c ω ^ p) * M ω) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hB, he, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (maximalConstant p C₂ Cₛ) := mul_le_mul_left' hω _
    _ = _ := by rw [← ENNReal.ofReal_mul hB]; congr 1; ring

theorem conditional_random_budget_high_moment [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    {p : ℝ} (hp : 2 < p) (hf : Martingale f F μ) (hzero : ∀ ω, f 0 ω = 0)
    (a : Ω → ℝ) (ha : Measurable[F 0] a) (b : ℕ → Ω → ℝ) (hb : ∀ n, Measurable (b n)) (hb0 : ∀ n ω, 0 ≤ b n ω)
    (hbudget : ∀ N ω, ∑ n ∈ Finset.range N, b n ω ≤ a ω)
    (C₂ Cₛ : ℝ) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hsecond : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (increment f n ω ^ 2)) ≤ᵐ[μ] fun ω => ENNReal.ofReal (C₂ * b n ω))
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|increment f n ω| ^ p)) ≤ᵐ[μ] fun ω => ENNReal.ofReal (Cₛ * b n ω ^ (p / 2)))
    : positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ, ENNReal.ofReal (|f n ω| ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (maximalConstant p C₂ Cₛ * a ω ^ (p / 2)) := by
  have hseq (n : ℕ) := conditional_budget_epsilon hp hf hzero a ha b hb hb0 hbudget
    C₂ Cₛ hC₂ hCₛ hsecond hhigh (1 / ((n : ℝ) + 1)) (by positivity)
  have hAll : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      positiveConditionalMoment (F 0) μ (fun ω => ⨆ k : ℕ, ENNReal.ofReal (|f k ω| ^ p)) ω ≤
        ENNReal.ofReal (maximalConstant p C₂ Cₛ * (a ω + 1 / ((n : ℝ) + 1)) ^ (p / 2)) :=
    ae_all_iff.mpr hseq
  filter_upwards [hAll] with ω hω
  have ht : Tendsto (fun n : ℕ => a ω + 1 / ((n : ℝ) + 1)) atTop (𝓝 (a ω)) := by
    simpa only [add_zero] using tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hr := ht.rpow_const (Or.inr (by linarith : 0 ≤ p / 2))
  have hc : Tendsto (fun n : ℕ => maximalConstant p C₂ Cₛ *
      (a ω + 1 / ((n : ℝ) + 1)) ^ (p / 2)) atTop
      (𝓝 (maximalConstant p C₂ Cₛ * a ω ^ (p / 2))) := tendsto_const_nhds.mul hr
  have hl := (ENNReal.continuous_ofReal.tendsto (maximalConstant p C₂ Cₛ * a ω ^ (p / 2))).comp hc
  exact ge_of_tendsto (x := (atTop : Filter ℕ)) hl (Eventually.of_forall hω)

end Paper002.Moment
