import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Paper002

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory

noncomputable def positiveConditionalLaw {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ≥0∞) :
    @Kernel Ω ℝ≥0∞ m inferInstance :=
  @condDistrib Ω Ω ℝ≥0∞ inferInstance inferInstance inferInstance mΩ m X id μ inferInstance

noncomputable def positiveConditionalMoment {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ≥0∞)
    (ω : Ω) : ℝ≥0∞ := ∫⁻ x, x ∂positiveConditionalLaw m μ X ω

theorem positive_moment_measurable {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ≥0∞) :
    Measurable[m] (positiveConditionalMoment m μ X) :=
  measurable_id.lintegral_kernel

theorem positive_moment_set_integral {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable X) (s : Set Ω) (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, positiveConditionalMoment m μ X ω ∂μ = ∫⁻ ω in s, X ω ∂μ := by
  let κ := positiveConditionalLaw m μ X
  haveI : IsMarkovKernel κ := by dsimp [κ, positiveConditionalLaw]; infer_instance
  let f : Ω × ℝ≥0∞ → ℝ≥0∞ := (Prod.fst ⁻¹' s).indicator Prod.snd
  have hf : @Measurable (Ω × ℝ≥0∞) ℝ≥0∞ (m.prod inferInstance) inferInstance f :=
    measurable_snd.indicator (hs.preimage measurable_fst)
  have hid : @Measurable Ω Ω mΩ m id := measurable_id'' hm
  have hd : (μ.trim hm) ⊗ₘ κ =
      @Measure.map Ω (Ω × ℝ≥0∞) mΩ (m.prod inferInstance) (fun ω => (ω, X ω)) μ := by
    simpa only [κ, positiveConditionalLaw, trim_eq_map hm] using
      (compProd_map_condDistrib (mβ := m) (X := id) (μ := μ) hX.aemeasurable)
  have hprod := Measure.lintegral_compProd (μ := μ.trim hm) (κ := κ) hf
  have hmap := @lintegral_map Ω (Ω × ℝ≥0∞) mΩ (m.prod inferInstance) μ f
    (fun ω => (ω, X ω)) hf (hid.prodMk hX)
  rw [hd, hmap] at hprod
  have hinner : (fun ω => ∫⁻ x, f (ω, x) ∂κ ω) = s.indicator (positiveConditionalMoment m μ X) := by
    funext ω
    by_cases hω : ω ∈ s <;> simp [f, Set.indicator, hω, positiveConditionalMoment, κ]
  rw [hinner, lintegral_trim hm ((positive_moment_measurable m μ X).indicator hs)] at hprod
  change (∫⁻ ω, s.indicator X ω ∂μ) =
    (∫⁻ ω, s.indicator (positiveConditionalMoment m μ X) ω ∂μ) at hprod
  rw [lintegral_indicator (hm s hs), lintegral_indicator (hm s hs)] at hprod
  exact hprod.symm

theorem positive_law_tail {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable X) (a : ℝ≥0∞) :
    (fun ω => (positiveConditionalLaw m μ X ω).real (Set.Ici a)) =ᵐ[μ]
      μ[(X ⁻¹' Set.Ici a).indicator (fun _ => (1 : ℝ)) | m] := by
  have hid : @Measurable Ω Ω mΩ m id := measurable_id'' hm
  simpa only [positiveConditionalLaw, MeasurableSpace.comap_id, id_eq] using
    (condDistrib_ae_eq_condExp (μ := μ) hid hX (s := Set.Ici a) measurableSet_Ici)

theorem positive_conditional_markov {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ≥0∞)
    (ω : Ω) (a K : ℝ) (ha : 0 < a) (hK0 : 0 ≤ K)
    (hK : positiveConditionalMoment m μ X ω ≤ ENNReal.ofReal K) :
    (positiveConditionalLaw m μ X ω).real (Set.Ici (ENNReal.ofReal a)) ≤ K / a := by
  have h := mul_meas_ge_le_lintegral (μ := positiveConditionalLaw m μ X ω)
    measurable_id (ENNReal.ofReal a)
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans hK)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hK0] at h'
  exact (le_div_iff₀ ha).mpr (by simpa only [measureReal_def, mul_comm] using h')

theorem positive_process_eventually_lt {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ≥0∞) (hX : ∀ n, Measurable[ℱ n] (X n))
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a (n + 1))
    (hsum : Summable (fun n => 1 / a (n + 1)))
    (hbounded : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ n, positiveConditionalMoment (ℱ n) μ (X (n + 1)) ω ≤ ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X n ω < ENNReal.ofReal (a n) := by
  let s : ℕ → Set Ω := fun n => X n ⁻¹' Set.Ici (ENNReal.ofReal (a n))
  have hs (n : ℕ) : MeasurableSet[ℱ n] (s n) := hX n measurableSet_Ici
  have htail : ∀ᵐ ω ∂μ, ∀ n,
      (positiveConditionalLaw (ℱ n) μ (X (n + 1)) ω).real
        (Set.Ici (ENNReal.ofReal (a (n + 1)))) =
      μ[(s (n + 1)).indicator (fun _ => (1 : ℝ)) | ℱ n] ω := by
    rw [ae_all_iff]
    intro n
    exact positive_law_tail (ℱ n) μ (ℱ.le n) (X (n + 1))
      ((hX (n + 1)).mono (ℱ.le (n + 1)) le_rfl) _
  filter_upwards [hbounded, htail, ae_mem_limsup_atTop_iff μ hs] with ω hω ht hbc
  obtain ⟨K, hK0, hK⟩ := hω
  have hnonneg (n : ℕ) : 0 ≤ μ[(s (n + 1)).indicator (fun _ => (1 : ℝ)) | ℱ n] ω := by
    rw [← ht n]
    exact ENNReal.toReal_nonneg
  have hbound (n : ℕ) : μ[(s (n + 1)).indicator (fun _ => (1 : ℝ)) | ℱ n] ω ≤ K * (1 / a (n + 1)) := by
    rw [← ht n, mul_one_div]
    exact positive_conditional_markov (ℱ n) μ (X (n + 1)) ω _ K (ha n) hK0 (hK n)
  have hsummable := (hsum.mul_left K).of_nonneg_of_le hnonneg hbound
  have hnot := (summable_iff_not_tendsto_nat_atTop_of_nonneg hnonneg).mp hsummable
  have hnotmem : ω ∉ limsup s atTop := fun h => hnot (hbc.mp h)
  simpa only [mem_limsup_iff_frequently_mem, Filter.not_frequently, s, Set.mem_preimage,
    Set.mem_Ici, not_le] using hnotmem

theorem noise_eventually_square_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (hw : ∀ n, Measurable[ℱ n] (w n))
    (ν γ : ℝ) (hν : 2 < ν) (hγ : 2 / ν < γ)
    (hmoment : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      positiveConditionalMoment (ℱ n) μ
        (fun x => ENNReal.ofReal (|w (n + 1) x| ^ ν)) ω ≤ ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, w n ω ^ 2 ≤ (n : ℝ) ^ γ := by
  have hν0 : 0 < ν := by linarith
  have hp : 1 < γ * ν / 2 := by
    have := (div_lt_iff₀ hν0).mp hγ
    linarith
  have hX (n : ℕ) : Measurable[ℱ n] (fun x => ENNReal.ofReal (|w n x| ^ ν)) :=
    ((continuous_abs.measurable.comp (hw n)).pow_const ν).ennreal_ofReal
  have hseries : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (γ * ν / 2)) := by
    convert (Real.summable_one_div_nat_add_rpow (1 : ℝ) (γ * ν / 2)).mpr hp using 1
    ext n
    rw [abs_of_nonneg (show (0 : ℝ) ≤ n + 1 by positivity)]
  have h := positive_process_eventually_lt μ ℱ
    (fun n x => ENNReal.ofReal (|w n x| ^ ν)) hX (fun n => (n : ℝ) ^ (γ * ν / 2))
    (fun n => Real.rpow_pos_of_pos (by positivity) _) (by simpa only [Nat.cast_add, Nat.cast_one] using hseries) hmoment
  filter_upwards [h] with ω hω
  filter_upwards [hω] with n hn
  have ha : 0 ≤ |w n ω| ^ ν := Real.rpow_nonneg (abs_nonneg _) _
  have hb : 0 ≤ (n : ℝ) ^ (γ * ν / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le
  rw [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at hr
  have hpow := Real.rpow_le_rpow ha hr (show 0 ≤ 2 / ν by positivity)
  rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg n)] at hpow
  have he1 : ν * (2 / ν) = (2 : ℝ) := by field_simp
  have he2 : (γ * ν / 2) * (2 / ν) = γ := by field_simp
  rw [he1, he2, Real.rpow_two, sq_abs] at hpow
  exact hpow

end Paper002
