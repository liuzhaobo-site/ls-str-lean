import LegacyPaper002.DifferenceMoment
import Mathlib.Analysis.PSeries
import Paper.MatrixMaxLayers

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace GramCov.LinearMartingale

theorem weighted_prefix_telescope (S : ℕ → ℝ) (a : ℝ) (hzero : S 0 = 0) (n : ℕ) :
    (∑ j ∈ Finset.range n, (a + (j : ℝ) + 1) * (S (j + 1) - S j)) =
      (a + n) * S n - ∑ j ∈ Finset.range n, S j := by
  induction n with
  | zero => simp [hzero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast
    ring

theorem weighted_prefix_bound (S : ℕ → ℝ) (a B : ℝ) (ha : 0 ≤ a)
    (hzero : S 0 = 0) (n : ℕ) (hbound : ∀ j, j ≤ n → |S j| ≤ B) :
    |∑ j ∈ Finset.range n, (a + (j : ℝ) + 1) * (S (j + 1) - S j)| ≤
      2 * (a + n) * B := by
  have hB : 0 ≤ B := (abs_nonneg (S 0)).trans (hbound 0 (Nat.zero_le n))
  rw [weighted_prefix_telescope S a hzero n]
  calc
    _ ≤ |(a + n) * S n| + |∑ j ∈ Finset.range n, S j| := abs_sub _ _
    _ ≤ (a + n) * B + (n : ℝ) * B := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a + (n : ℝ))]
        exact mul_le_mul_of_nonneg_left (hbound n le_rfl) (by positivity)
      · exact (Finset.abs_sum_le_sum_abs _ _).trans (by
          calc
            (∑ j ∈ Finset.range n, |S j|) ≤ ∑ j ∈ Finset.range n, B :=
              Finset.sum_le_sum fun j hj => hbound j (Finset.mem_range.mp hj).le
            _ = (n : ℝ) * B := by simp)
    _ ≤ _ := by nlinarith [mul_nonneg ha hB]

open Paper002 Paper002.Moment

theorem positive_moment_iSup_bound {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X : ℕ → Ω → ℝ≥0∞) (hX : ∀ n, Measurable (X n))
    (hmono : Monotone X) (C : Ω → ℝ≥0∞) (hC : Measurable[m] C)
    (hbound : ∀ n, positiveConditionalMoment m μ (X n) ≤ᵐ[μ] C) :
    positiveConditionalMoment m μ (fun ω => ⨆ n : ℕ, X n ω) ≤ᵐ[μ] C := by
  apply positive_moment_le_of_integrals m μ hm _ C (Measurable.iSup hX) hC
  intro T hT
  rw [lintegral_iSup hX hmono]
  apply iSup_le
  intro n
  rw [← positive_moment_set_integral m μ hm (X n) (hX n) T hT]
  exact lintegral_mono_ae (ae_restrict_of_ae (hbound n))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem small_difference_supremum_bound (F : Filtration ℕ mΩ) (D : ℕ → Ω → ℝ)
    (hD : ∀ n, Measurable[F (n + 1)] (D n)) (hI : ∀ n, Integrable (D n) μ)
    (hmean : ∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0)
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (K : ℝ≥0∞)
    (hbudget : ∀ N, (fun ω => ∑ j ∈ Finset.range N,
      positiveConditionalMoment (F 0) μ (fun x => ENNReal.ofReal (|D j x| ^ p)) ω)
        ≤ᵐ[μ] fun _ => K) :
    positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ,
      ENNReal.ofReal (|differenceSum D n ω| ^ p)) ≤ᵐ[μ]
        fun _ => ENNReal.ofReal (smallConstant p) * K := by
  have hmart := difference_martingale F D (fun n => (hD n).stronglyMeasurable) hI hmean
  let M : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal ((Doob.runMax (fun j x => |differenceSum D j x|) n ω) ^ p)
  have hM (n : ℕ) : Measurable (M n) :=
    ((Doob.runMax_measurable (Doob.absolute_martingale_submartingale hmart) n).pow_const p).ennreal_ofReal
  have hmono : Monotone M := by
    intro n k hnk ω
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow (Doob.runMax_nonneg (fun _ _ => abs_nonneg _) _ _) _ (by linarith)
    exact Finset.sup'_mono _ (Finset.range_mono (Nat.succ_le_succ hnk)) _
  have hB (n : ℕ) : positiveConditionalMoment (F 0) μ (M n) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal (smallConstant p) * K := by
    filter_upwards [small_difference_maximal F D hD hI hmean p hp hp2 n, hbudget n] with ω hm hb
    exact hm.trans (mul_le_mul_left' hb _)
  have hall := positive_moment_iSup_bound (F 0) μ (F.le 0) M hM hmono
    (fun _ => ENNReal.ofReal (smallConstant p) * K) measurable_const hB
  have hS (n : ℕ) : Measurable (fun ω => ENNReal.ofReal (|differenceSum D n ω| ^ p)) :=
    ((continuous_abs.measurable.comp ((hmart.stronglyMeasurable n).measurable.mono (F.le n) le_rfl)).pow_const p).ennreal_ofReal
  have hle := positive_moment_mono (F 0) μ (F.le 0) _ _ (Measurable.iSup hS)
    (Measurable.iSup hM) (ae_of_all μ fun ω => iSup_le fun n => le_iSup_of_le n
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (by
        exact Finset.le_sup' (fun j => |differenceSum D j ω|) (Finset.mem_range.mpr (Nat.lt_succ_self n))) (by linarith))))
  exact hle.trans hall

theorem normalized_prefix_identity (D : ℕ → ℝ) (a : ℝ) (ha : 0 < a) (n : ℕ) :
    (∑ j ∈ Finset.range n, D j) =
      (a + n) * (∑ j ∈ Finset.range n, D j / (a + (j : ℝ) + 1)) -
        ∑ k ∈ Finset.range n, (∑ j ∈ Finset.range k, D j / (a + (j : ℝ) + 1)) := by
  let S : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, D j / (a + (j : ℝ) + 1)
  have hinc (j : ℕ) : S (j + 1) - S j = D j / (a + (j : ℝ) + 1) := by
    simp only [S, Finset.sum_range_succ, add_sub_cancel_left]
  have ht := weighted_prefix_telescope S a (by simp [S]) n
  rw [show (∑ j ∈ Finset.range n, (a + (j : ℝ) + 1) * (S (j + 1) - S j)) =
      ∑ j ∈ Finset.range n, D j by
    apply Finset.sum_congr rfl
    intro j _
    rw [hinc j, mul_div_cancel₀ _ (by positivity : a + (j : ℝ) + 1 ≠ 0)]] at ht
  exact ht

theorem normalized_prefix_bound (D : ℕ → ℝ) (a B : ℝ) (ha : 0 < a) (n : ℕ)
    (hbound : ∀ k, k ≤ n → |∑ j ∈ Finset.range k, D j / (a + (j : ℝ) + 1)| ≤ B) :
    |∑ j ∈ Finset.range n, D j| ≤ 2 * (a + n) * B := by
  rw [normalized_prefix_identity D a ha n]
  let S : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, D j / (a + (j : ℝ) + 1)
  rw [← weighted_prefix_telescope S a (by simp [S]) n]
  exact weighted_prefix_bound S a B ha.le (by simp [S]) n hbound

theorem conditional_tail_of_subset {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable X) (E : Set Ω) (hE : MeasurableSet E)
    (a K : ℝ) (ha : 0 < a) (hK : 0 ≤ K)
    (hsub : E ⊆ X ⁻¹' Set.Ici (ENNReal.ofReal a))
    (hbound : positiveConditionalMoment m μ X ≤ᵐ[μ] fun _ => ENNReal.ofReal K) :
    μ[E.indicator (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ] fun _ => K / a := by
  let T : Set Ω := X ⁻¹' Set.Ici (ENNReal.ofReal a)
  have hT : MeasurableSet T := hX measurableSet_Ici
  have hind : E.indicator (fun _ => (1 : ℝ)) ≤ T.indicator (fun _ => (1 : ℝ)) := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (show ω ∈ T from hsub hω)]
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hmono := condExp_mono (μ := μ) (m := m)
    ((integrable_const (1 : ℝ)).indicator hE) ((integrable_const (1 : ℝ)).indicator hT)
    (ae_of_all μ hind)
  filter_upwards [hmono, positive_law_tail m μ hm X hX (ENNReal.ofReal a), hbound]
    with ω hmono he hb
  apply hmono.trans
  rw [← he]
  exact positive_conditional_markov m μ X ω a K ha hK hb

theorem scaled_initial_power_moment (F : Filtration ℕ mΩ) (D : Ω → ℝ)
    (hD : Measurable D) (p q : ℝ) (hq : 0 ≤ q) :
    positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|q * D ω| ^ p)) =ᵐ[μ]
      fun ω => ENNReal.ofReal (q ^ p) *
        positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|D ω| ^ p)) ω := by
  have he : (fun ω => ENNReal.ofReal (|q * D ω| ^ p)) =
      fun ω => ENNReal.ofReal (q ^ p) * ENNReal.ofReal (|D ω| ^ p) := by
    funext ω
    rw [abs_mul, abs_of_nonneg hq, Real.mul_rpow hq (abs_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg hq _)]
  rw [he]
  exact positive_moment_pullout (F 0) μ (F.le 0) _ _
    ((continuous_abs.measurable.comp hD).pow_const p).ennreal_ofReal measurable_const

theorem normalized_difference_supremum (F : Filtration ℕ mΩ) (D : ℕ → Ω → ℝ)
    (hD : ∀ n, Measurable[F (n + 1)] (D n)) (hI : ∀ n, Integrable (D n) μ)
    (hmean : ∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0)
    (p a C : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (ha : 1 ≤ a) (hC : 0 ≤ C)
    (hmom : ∀ n, positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|D n ω| ^ p))
      ≤ᵐ[μ] fun _ => ENNReal.ofReal C) :
    positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ,
      ENNReal.ofReal (|∑ j ∈ Finset.range n, D j ω / (a + (j : ℝ) + 1)| ^ p)) ≤ᵐ[μ]
        fun _ => ENNReal.ofReal (smallConstant p * C * (1 + 1 / (p - 1)) * a ^ (1 - p)) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hp0 : 0 < p - 1 := by linarith
  let X : ℕ → Ω → ℝ := fun n ω => D n ω / (a + (n : ℝ) + 1)
  have hX (n : ℕ) : Measurable[F (n + 1)] (X n) := (hD n).div_const _
  have hXi (n : ℕ) : Integrable (X n) μ := (hI n).div_const _
  have hXm (n : ℕ) : μ[X n | F n] =ᵐ[μ] fun _ => 0 := by
    have he : X n = (a + (n : ℝ) + 1)⁻¹ • D n := by
      funext ω; simp [X, div_eq_mul_inv, mul_comm]
    rw [he]
    filter_upwards [condExp_smul (a + (n : ℝ) + 1)⁻¹ (D n) (F n), hmean n] with ω he hz
    simpa only [Pi.smul_apply, smul_eq_mul, hz, mul_zero] using he
  have hpower (n : ℕ) : ((a + (n : ℝ) + 1)⁻¹) ^ p = (a + (n : ℝ) + 1) ^ (-p) := by
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  have hscaled (n : ℕ) : positiveConditionalMoment (F 0) μ
      (fun ω => ENNReal.ofReal (|X n ω| ^ p)) ≤ᵐ[μ]
        fun _ => ENNReal.ofReal (C * (a + (n : ℝ)) ^ (-p)) := by
    have he := scaled_initial_power_moment (μ := μ) F (D n) ((hD n).mono (F.le (n + 1)) le_rfl)
      p (a + (n : ℝ) + 1)⁻¹ (by positivity)
    have hle : (a + (n : ℝ) + 1) ^ (-p) ≤ (a + (n : ℝ)) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have heX : (fun ω => ENNReal.ofReal (|X n ω| ^ p)) =
        (fun ω => ENNReal.ofReal (|(a + (n : ℝ) + 1)⁻¹ * D n ω| ^ p)) := by
      funext ω; simp [X, div_eq_mul_inv, mul_comm]
    rw [heX]
    filter_upwards [he, hmom n] with ω he hb
    rw [he, hpower]
    calc
      _ ≤ ENNReal.ofReal ((a + (n : ℝ) + 1) ^ (-p)) * ENNReal.ofReal C := mul_le_mul_left' hb _
      _ = ENNReal.ofReal (C * (a + (n : ℝ) + 1) ^ (-p)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]; congr 1; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle hC)
  let B := C * (1 + 1 / (p - 1)) * a ^ (1 - p)
  have hbudget (N : ℕ) : (fun ω => ∑ j ∈ Finset.range N,
      positiveConditionalMoment (F 0) μ (fun x => ENNReal.ofReal (|X j x| ^ p)) ω)
        ≤ᵐ[μ] fun _ => ENNReal.ofReal B := by
    filter_upwards [ae_all_iff.mpr hscaled] with ω hω
    calc
      _ ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (C * (a + (j : ℝ)) ^ (-p)) :=
        Finset.sum_le_sum fun j _ => hω j
      _ = ENNReal.ofReal (C * ∑ j ∈ Finset.range N, (a + (j : ℝ)) ^ (-p)) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
        intro j _; positivity
      _ ≤ ENNReal.ofReal B := by
        apply ENNReal.ofReal_le_ofReal
        have hb := matrixmax_shifted_power_partial a p ha0 hp N
        have hr : a ^ (-p) ≤ a ^ (1 - p) := Real.rpow_le_rpow_of_exponent_le ha (by linarith)
        dsimp only [B]
        have ht : (∑ j ∈ Finset.range N, (a + (j : ℝ)) ^ (-p)) ≤
            (1 + 1 / (p - 1)) * a ^ (1 - p) := by
          have he : (1 + 1 / (p - 1)) * a ^ (1 - p) =
              a ^ (1 - p) + a ^ (1 - p) / (p - 1) := by ring
          rw [he]
          exact hb.trans (add_le_add_right hr _)
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht hC
  have h := small_difference_supremum_bound F X hX hXi hXm p hp hp2 (ENNReal.ofReal B) hbudget
  have hB : 0 ≤ B := by dsimp [B]; positivity
  simpa only [differenceSum, X, ← ENNReal.ofReal_mul (small_constant_pos hp).le,
    B, mul_assoc] using h

theorem normalized_linear_tail (F : Filtration ℕ mΩ) (D : ℕ → Ω → ℝ)
    (hD : ∀ n, Measurable[F (n + 1)] (D n)) (hI : ∀ n, Integrable (D n) μ)
    (hmean : ∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0)
    (p a C δ : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (ha : 1 ≤ a) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hmom : ∀ n, positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|D n ω| ^ p))
      ≤ᵐ[μ] fun _ => ENNReal.ofReal C) :
    μ[({ω | ∃ n : ℕ, 2 * (a + n) * δ < |∑ j ∈ Finset.range n, D j ω|}).indicator
        (fun _ => (1 : ℝ)) | F 0] ≤ᵐ[μ]
      fun _ => (smallConstant p * C * (1 + 1 / (p - 1)) * a ^ (1 - p)) / δ ^ p := by
  let X : Ω → ℝ≥0∞ := fun ω => ⨆ n : ℕ,
    ENNReal.ofReal (|∑ j ∈ Finset.range n, D j ω / (a + (j : ℝ) + 1)| ^ p)
  have hX : Measurable X := by
    apply Measurable.iSup
    intro n
    exact ((continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ =>
      ((hD j).mono (F.le (j + 1)) le_rfl).div_const _)).pow_const p).ennreal_ofReal
  have hE : MeasurableSet {ω | ∃ n : ℕ, 2 * (a + n) * δ < |∑ j ∈ Finset.range n, D j ω|} := by
    simp only [Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro n
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ =>
        (hD j).mono (F.le (j + 1)) le_rfl))
  apply conditional_tail_of_subset (F 0) μ (F.le 0) X hX _ hE (δ ^ p)
    (smallConstant p * C * (1 + 1 / (p - 1)) * a ^ (1 - p))
    (Real.rpow_pos_of_pos hδ _) (by
      have hp0 : 0 < p - 1 := by linarith
      have hsmall := (small_constant_pos hp).le
      positivity) _ (normalized_difference_supremum F D hD hI hmean p a C hp hp2 ha hC hmom)
  rintro ω ⟨n, hn⟩
  have hex : ∃ k : ℕ, k ≤ n ∧ δ < |∑ j ∈ Finset.range k, D j ω / (a + (j : ℝ) + 1)| := by
    by_contra h
    push_neg at h
    have hb := normalized_prefix_bound (fun j => D j ω) a δ (by linarith) n h
    exact hn.not_ge hb
  obtain ⟨k, _, hk⟩ := hex
  exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hδ.le hk.le (by linarith))).trans
    (le_iSup (fun n => ENNReal.ofReal (|∑ j ∈ Finset.range n, D j ω / (a + (j : ℝ) + 1)| ^ p)) k)

theorem linear_martingale_tail (p C ε : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : Filtration ℕ mΩ) (D : ℕ → Ω → ℝ),
      (∀ n, Measurable[F (n + 1)] (D n)) → (∀ n, Integrable (D n) μ) →
      (∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|D n ω| ^ p))
        ≤ᵐ[μ] fun _ => ENNReal.ofReal C) →
      ∀ R : ℝ, 1 ≤ R →
        μ[({ω | ∃ n : ℕ, ε * n + R < |∑ j ∈ Finset.range n, D j ω|}).indicator
          (fun _ => (1 : ℝ)) | F 0] ≤ᵐ[μ] fun _ => K * R ^ (1 - p) := by
  let α := min ε 1
  have hα : 0 < α := lt_min hε zero_lt_one
  have hα1 : α ≤ 1 := min_le_right _ _
  have hαε : α ≤ ε := min_le_left _ _
  have hp0 : 0 < p - 1 := by linarith
  let B := smallConstant p * C * (1 + 1 / (p - 1))
  let K := B / (α ^ (1 - p) * (α / 2) ^ p)
  have hB : 0 ≤ B := by dsimp [B]; have hs := (small_constant_pos hp).le; positivity
  have hK : 0 ≤ K := div_nonneg hB (by positivity)
  refine ⟨K, hK, ?_⟩
  intro F D hD hI hmean hmom R hR
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have ha : 1 ≤ R / α := (le_div_iff₀ hα).mpr (by linarith)
  have hδ : 0 < α / 2 := by positivity
  have h := normalized_linear_tail F D hD hI hmean p (R / α) C (α / 2) hp hp2 ha hC hδ hmom
  let E : Set Ω := {ω | ∃ n : ℕ, ε * n + R < |∑ j ∈ Finset.range n, D j ω|}
  let T : Set Ω := {ω | ∃ n : ℕ, 2 * (R / α + n) * (α / 2) < |∑ j ∈ Finset.range n, D j ω|}
  have hsumM (n : ℕ) : Measurable (fun ω => |∑ j ∈ Finset.range n, D j ω|) :=
    continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ => (hD j).mono (F.le (j + 1)) le_rfl)
  have hE : MeasurableSet E := by
    change MeasurableSet {ω | ∃ n : ℕ, ε * n + R < |∑ j ∈ Finset.range n, D j ω|}
    simp only [Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (hsumM n)
  have hT : MeasurableSet T := by
    change MeasurableSet {ω | ∃ n : ℕ, 2 * (R / α + n) * (α / 2) < |∑ j ∈ Finset.range n, D j ω|}
    simp only [Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (hsumM n)
  have hsub : E ⊆ T := by
    rintro ω ⟨n, hn⟩
    refine ⟨n, lt_of_le_of_lt ?_ hn⟩
    have he : 2 * (R / α + (n : ℝ)) * (α / 2) = R + α * n := by
      field_simp
    rw [he]
    have hmul := mul_le_mul_of_nonneg_right hαε (Nat.cast_nonneg n)
    linarith
  have hind : E.indicator (fun _ => (1 : ℝ)) ≤ T.indicator (fun _ => (1 : ℝ)) := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hsub hω)]
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hc := condExp_mono (μ := μ) (m := F 0)
    ((integrable_const (1 : ℝ)).indicator hE) ((integrable_const (1 : ℝ)).indicator hT) (ae_of_all μ hind)
  have hrate : (smallConstant p * C * (1 + 1 / (p - 1)) * (R / α) ^ (1 - p)) / (α / 2) ^ p =
      K * R ^ (1 - p) := by
    rw [Real.div_rpow hR0.le hα.le]
    dsimp only [K, B]
    ring
  filter_upwards [hc, h] with ω hc hh
  exact hc.trans (by simpa only [hrate] using hh)

end GramCov.LinearMartingale
