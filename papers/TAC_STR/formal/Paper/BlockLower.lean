import Paper.MartingaleLinear
import LegacyPaper002.DifferenceMoment
import LegacyPaper002.WindowBound
import Paper.NoiseSquareLaw
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.BlockLower

theorem integral_abs_power (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℝ) (hp : 1 ≤ p) (hi : Integrable (fun x : ℝ => x) ν)
    (hip : Integrable (fun x : ℝ => |x| ^ p) ν) :
    |∫ x : ℝ, x ∂ν| ^ p ≤ ∫ x : ℝ, |x| ^ p ∂ν := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hn : |∫ x : ℝ, x ∂ν| ≤ ∫ x : ℝ, |x| ∂ν := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x : ℝ => x)
  apply (Real.rpow_le_rpow (abs_nonneg _) hn hp0).trans
  exact (convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const hp0).continuousOn
    isClosed_Ici (ae_of_all ν fun x => abs_nonneg x) hi.norm hip

theorem conditional_abs_power {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (W : Ω → ℝ) (hW : Measurable W) (p : ℝ) (hp : 1 ≤ p)
    (hi : Integrable W μ) (hip : Integrable (fun ω => |W ω| ^ p) μ) :
    (fun ω => |(μ[W | m]) ω| ^ p) ≤ᵐ[μ] μ[(fun ω => |W ω| ^ p) | m] := by
  let κ : @Kernel Ω ℝ m inferInstance :=
    @condDistrib Ω Ω ℝ inferInstance inferInstance inferInstance mΩ m W id μ inferInstance
  have hid : @Measurable Ω Ω mΩ m id := measurable_id'' hm
  have hmW : @Measurable Ω (Ω × ℝ) mΩ (m.prod inferInstance) (fun ω => (id ω, W ω)) := hid.prodMk hW
  letI : MeasurableSpace (Ω × ℝ) := m.prod inferInstance
  have hiMap : Integrable (fun x : Ω × ℝ => x.2)
      (@Measure.map Ω (Ω × ℝ) mΩ (m.prod inferInstance) (fun ω => (id ω, W ω)) μ) := by
    exact (integrable_map_measure measurable_snd.aestronglyMeasurable hmW.aemeasurable).mpr hi
  have hpMap : Integrable (fun x : Ω × ℝ => |x.2| ^ p)
      (@Measure.map Ω (Ω × ℝ) mΩ (m.prod inferInstance) (fun ω => (id ω, W ω)) μ) := by
    exact (integrable_map_measure ((continuous_abs.measurable.comp measurable_snd).pow_const p).aestronglyMeasurable
      hmW.aemeasurable).mpr hip
  have he := condExp_ae_eq_integral_condDistrib (μ := μ) hid hW.aemeasurable stronglyMeasurable_id hi
  have hep := condExp_ae_eq_integral_condDistrib (μ := μ) hid hW.aemeasurable
    (continuous_abs.measurable.pow_const p).stronglyMeasurable hip
  have hki : ∀ᵐ ω ∂μ, Integrable (fun y : ℝ => y) (κ ω) :=
    @Integrable.condDistrib_ae Ω Ω ℝ ℝ inferInstance inferInstance inferInstance inferInstance
      mΩ μ inferInstance id W m (fun x => x.2) (@Measurable.aemeasurable Ω Ω mΩ m id μ hid) hW.aemeasurable hiMap
  have hkip : ∀ᵐ ω ∂μ, Integrable (fun y : ℝ => |y| ^ p) (κ ω) :=
    @Integrable.condDistrib_ae Ω Ω ℝ ℝ inferInstance inferInstance inferInstance inferInstance
      mΩ μ inferInstance id W m (fun x => |x.2| ^ p) (@Measurable.aemeasurable Ω Ω mΩ m id μ hid) hW.aemeasurable hpMap
  simp only [MeasurableSpace.comap_id, id_eq] at he hep hki hkip
  filter_upwards [he, hep, hki, hkip] with ω he hep hki hkip
  rw [he, hep]
  exact integral_abs_power (κ ω) p hp hki hkip

theorem initial_projection_power_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (n : ℕ)
    (W : Ω → ℝ) (hW : Measurable W) (p C : ℝ) (hp : 1 < p)
    (hmom : positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|W ω| ^ p))
      ≤ᵐ[μ] fun _ => ENNReal.ofReal C) :
    positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|(μ[W | F n]) ω| ^ p))
      ≤ᵐ[μ] fun _ => ENNReal.ofReal C := by
  have hLp := memLp_of_positive_power_bound (F 0) μ (F.le 0) W hW p C (by linarith) hmom
  have hi : Integrable W μ := hLp.integrable (by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le)
  have hip := GramCov.NoiseSquare.absolute_power_integrable (by linarith : 0 < p) hLp
  have hpMeas : Measurable (fun ω => |W ω| ^ p) := (continuous_abs.measurable.comp hW).pow_const p
  have hj := conditional_abs_power (F n) μ (F.le n) W hW p hp.le hi hip
  have he := positive_moment_ofReal (F n) μ (F.le n) (fun ω => |W ω| ^ p) hpMeas hip
    (ae_of_all μ fun ω => Real.rpow_nonneg (abs_nonneg _) _)
  have hpoint : (fun ω => ENNReal.ofReal (|(μ[W | F n]) ω| ^ p)) ≤ᵐ[μ]
      positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (|W ω| ^ p)) := by
    filter_upwards [hj, he] with ω hj he
    rw [he]
    exact ENNReal.ofReal_le_ofReal hj
  have hX : Measurable (fun ω => ENNReal.ofReal (|(μ[W | F n]) ω| ^ p)) :=
    ((continuous_abs.measurable.comp (stronglyMeasurable_condExp.measurable.mono (F.le n) le_rfl)).pow_const p).ennreal_ofReal
  have hmon := positive_moment_mono (F 0) μ (F.le 0) _ _ hX
    ((positive_moment_measurable (F n) μ _).mono (F.le n) le_rfl) hpoint
  have ht := positive_moment_tower (F 0) (F n) μ (F.mono (Nat.zero_le n)) (F.le n)
    (fun ω => ENNReal.ofReal (|W ω| ^ p)) hpMeas.ennreal_ofReal
  filter_upwards [hmon, ht, hmom] with ω hmon ht hmom
  exact hmon.trans (ht.le.trans hmom)

theorem centered_block_power_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (n : ℕ)
    (W : Ω → ℝ) (hW : Measurable W) (p C : ℝ) (hp : 1 < p) (hC : 0 ≤ C)
    (hmom : positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|W ω| ^ p))
      ≤ᵐ[μ] fun _ => ENNReal.ofReal C) :
    positiveConditionalMoment (F 0) μ
      (fun ω => ENNReal.ofReal (|W ω - (μ[W | F n]) ω| ^ p))
      ≤ᵐ[μ] fun _ => ENNReal.ofReal (2 * 2 ^ p * C) := by
  have hP := initial_projection_power_moment μ F n W hW p C hp hmom
  have hCE : Measurable (μ[W | F n]) := stronglyMeasurable_condExp.measurable.mono (F.le n) le_rfl
  have hx := ((continuous_abs.measurable.comp hW).pow_const p).ennreal_ofReal
  have hy := ((continuous_abs.measurable.comp hCE).pow_const p).ennreal_ofReal
  have hz := ((continuous_abs.measurable.comp (hW.sub hCE)).pow_const p).ennreal_ofReal
  have h := positive_moment_weighted_add (F 0) μ (F.le 0) _ _ _ hz hx hy
    (ENNReal.ofReal (2 ^ p)) (ENNReal.ofReal (2 ^ p)) (ENNReal.ofReal C) (ENNReal.ofReal C)
    (fun ω => by
      calc
        _ ≤ ENNReal.ofReal (2 ^ p * (|W ω| ^ p + |(μ[W | F n]) ω| ^ p)) :=
          ENNReal.ofReal_le_ofReal (GramCov.NoiseSquare.absolute_sub_power_bound _ _ p (by linarith))
        _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add
            (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _), mul_add]
          rfl) hmom hP
  have he : ENNReal.ofReal (2 ^ p) * ENNReal.ofReal C + ENNReal.ofReal (2 ^ p) * ENNReal.ofReal C =
      ENNReal.ofReal (2 * 2 ^ p * C) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  simpa only [he] using h

theorem centered_blocks_mean_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (W : ℕ → Ω → ℝ) (hI : ∀ n, Integrable (W n) μ) (n : ℕ) :
    μ[(fun ω => W n ω - (μ[W n | F n]) ω) | F n] =ᵐ[μ] fun _ => 0 := by
  have he : μ[μ[W n | F n] | F n] = μ[W n | F n] :=
    condExp_of_stronglyMeasurable (F.le n) stronglyMeasurable_condExp integrable_condExp
  filter_upwards [condExp_sub (hI n) integrable_condExp (F n)] with ω hω
  calc
    _ = (μ[W n | F n]) ω - (μ[μ[W n | F n] | F n]) ω := hω
    _ = 0 := by rw [congrFun he ω]; ring

theorem positive_drift_block_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p C c : ℝ)
    (hp : 1 < p) (hp2 : p ≤ 2) (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : Filtration ℕ mΩ) (W : ℕ → Ω → ℝ),
      (∀ n, Measurable[F (n + 1)] (W n)) →
      (∀ n, positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|W n ω| ^ p))
        ≤ᵐ[μ] fun _ => ENNReal.ofReal C) →
      (∀ n, (fun _ => c) ≤ᵐ[μ] μ[W n | F n]) →
      ∀ R : ℝ, 1 ≤ R →
        μ[({ω | ∃ n : ℕ, (∑ j ∈ Finset.range n, W j ω) < c / 2 * n - R}).indicator
          (fun _ => (1 : ℝ)) | F 0] ≤ᵐ[μ] fun _ => K * R ^ (1 - p) := by
  have hCd : 0 ≤ 2 * 2 ^ p * C := by positivity
  obtain ⟨K, hK, htail⟩ := GramCov.LinearMartingale.linear_martingale_tail (μ := μ)
    p (2 * 2 ^ p * C) (c / 2) hp hp2 hCd (by positivity)
  refine ⟨K, hK, ?_⟩
  intro F W hW hmom hdrift R hR
  let D : ℕ → Ω → ℝ := fun n ω => W n ω - (μ[W n | F n]) ω
  have hWI (n : ℕ) : Integrable (W n) μ := by
    have hl := memLp_of_positive_power_bound (F 0) μ (F.le 0) (W n)
      ((hW n).mono (F.le (n + 1)) le_rfl) p C (by linarith) (hmom n)
    exact hl.integrable (by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le)
  have hD (n : ℕ) : Measurable[F (n + 1)] (D n) :=
    (hW n).sub (stronglyMeasurable_condExp.measurable.mono (F.mono (Nat.le_succ n)) le_rfl)
  have hDI (n : ℕ) : Integrable (D n) μ := (hWI n).sub integrable_condExp
  have hDm (n : ℕ) : μ[D n | F n] =ᵐ[μ] fun _ => 0 := centered_blocks_mean_zero μ F W hWI n
  have hDp (n : ℕ) : positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|D n ω| ^ p))
      ≤ᵐ[μ] fun _ => ENNReal.ofReal (2 * 2 ^ p * C) :=
    centered_block_power_moment μ F n (W n) ((hW n).mono (F.le (n + 1)) le_rfl) p C hp hC (hmom n)
  have ht := htail F D hD hDI hDm hDp R hR
  let E : Set Ω := {ω | ∃ n : ℕ, (∑ j ∈ Finset.range n, W j ω) < c / 2 * n - R}
  let T : Set Ω := {ω | ∃ n : ℕ, c / 2 * n + R < |∑ j ∈ Finset.range n, D j ω|}
  have hE : MeasurableSet E := by
    change MeasurableSet {ω | ∃ n : ℕ, (∑ j ∈ Finset.range n, W j ω) < c / 2 * n - R}
    simp only [Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt
      (Finset.measurable_sum _ fun j _ => (hW j).mono (F.le (j + 1)) le_rfl) measurable_const
  have hT : MeasurableSet T := by
    change MeasurableSet {ω | ∃ n : ℕ, c / 2 * n + R < |∑ j ∈ Finset.range n, D j ω|}
    simp only [Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ =>
        (hD j).mono (F.le (j + 1)) le_rfl))
  have hind : E.indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ] T.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_all_iff.mpr hdrift] with ω hω
    have hsub : ω ∈ E → ω ∈ T := by
      rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have hm : c * n ≤ ∑ j ∈ Finset.range n, (μ[W j | F j]) ω := by
        calc
          _ = ∑ j ∈ Finset.range n, c := by simp; ring
          _ ≤ _ := Finset.sum_le_sum fun j _ => hω j
      have hs : (∑ j ∈ Finset.range n, D j ω) =
          (∑ j ∈ Finset.range n, W j ω) - ∑ j ∈ Finset.range n, (μ[W j | F j]) ω :=
        Finset.sum_sub_distrib _ _
      have ha := neg_le_abs (∑ j ∈ Finset.range n, D j ω)
      linarith
    by_cases hmem : ω ∈ E
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hsub hmem)]
    · rw [Set.indicator_of_notMem hmem]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hCE := condExp_mono (μ := μ) (m := F 0)
    ((integrable_const (1 : ℝ)).indicator hE) ((integrable_const (1 : ℝ)).indicator hT) hind
  exact hCE.trans ht

def prependFiltration {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (hm : m ≤ F 0) : Filtration ℕ mΩ where
  seq
    | 0 => m
    | n + 1 => F n
  mono' := by
    intro i j hij
    cases i with
    | zero =>
      cases j with
      | zero => exact le_rfl
      | succ j => exact hm.trans (F.mono (Nat.zero_le j))
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact F.mono (by omega)
  le' := by
    intro n
    cases n with
    | zero => exact hm.trans (F.le 0)
    | succ n => exact F.le n

def prependBlocks {Ω : Type*} (c : ℝ) (W : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => c
  | n + 1 => W n

theorem prepend_blocks_prefix {Ω : Type*} (c : ℝ) (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (∑ j ∈ Finset.range (n + 1), prependBlocks c W j ω) = c + ∑ j ∈ Finset.range n, W j ω := by
  rw [Finset.sum_range_succ']
  simp only [prependBlocks]
  ring

theorem positive_drift_smaller_initial_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p C c : ℝ)
    (hp : 1 < p) (hp2 : p ≤ 2) (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : Filtration ℕ mΩ) (m : MeasurableSpace Ω) (hm : m ≤ F 0)
      (W : ℕ → Ω → ℝ),
      letI : MeasurableSpace Ω := mΩ;
      (∀ n, Measurable[F (n + 1)] (W n)) →
      (∀ n, positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|W n ω| ^ p))
        ≤ᵐ[μ] fun _ => ENNReal.ofReal C) →
      (∀ n, (fun _ => c) ≤ᵐ[μ] μ[W n | F n]) →
      ∀ R : ℝ, 1 ≤ R →
        μ[({ω | ∃ n : ℕ, (∑ j ∈ Finset.range n, W j ω) < c / 2 * n - (R + c / 2)}).indicator
          (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ] fun _ => K * R ^ (1 - p) := by
  let C' := max C (c ^ p)
  obtain ⟨K, hK, htail⟩ := positive_drift_block_tail μ p C' c hp hp2
    (hC.trans (le_max_left _ _)) hc
  refine ⟨K, hK, ?_⟩
  intro F m hm W
  letI : MeasurableSpace Ω := mΩ
  intro hW hmom hdrift R hR
  let G := prependFiltration m F hm
  let U := prependBlocks c W
  have hU (n : ℕ) : Measurable[G (n + 1)] (U n) := by
    cases n with
    | zero => exact measurable_const
    | succ n => exact hW n
  have hUp (n : ℕ) : positiveConditionalMoment (G 0) μ
      (fun ω => ENNReal.ofReal (|U n ω| ^ p)) ≤ᵐ[μ] fun _ => ENNReal.ofReal C' := by
    cases n with
    | zero =>
      have he := positive_moment_ofReal m μ (hm.trans (F.le 0)) (fun _ => c ^ p)
        measurable_const (integrable_const _) (ae_of_all μ fun _ => Real.rpow_nonneg hc.le _)
      filter_upwards [he] with ω he
      change positiveConditionalMoment m μ (fun _ => ENNReal.ofReal (|c| ^ p)) ω ≤ _
      rw [abs_of_pos hc, he, condExp_const (hm.trans (F.le 0))]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    | succ n => exact (hmom n).trans (ae_of_all μ fun _ => ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hUd (n : ℕ) : (fun _ => c) ≤ᵐ[μ] μ[U n | G n] := by
    cases n with
    | zero =>
      change (fun _ => c) ≤ᵐ[μ] μ[(fun _ => c) | m]
      rw [condExp_const (hm.trans (F.le 0))]
    | succ n => exact hdrift n
  have ht := htail G U hU hUp hUd R hR
  let E : Set Ω := {ω | ∃ n : ℕ, (∑ j ∈ Finset.range n, W j ω) < c / 2 * n - (R + c / 2)}
  let T : Set Ω := {ω | ∃ n : ℕ, (∑ j ∈ Finset.range n, U j ω) < c / 2 * n - R}
  have hE : MeasurableSet E := by
    simp only [E, Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt
      (Finset.measurable_sum _ fun j _ => (hW j).mono (F.le (j + 1)) le_rfl) measurable_const
  have hT : MeasurableSet T := by
    simp only [T, Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt
      (Finset.measurable_sum _ fun j _ => (hU j).mono (G.le (j + 1)) le_rfl) measurable_const
  have hsub : E ⊆ T := by
    rintro ω ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    rw [prepend_blocks_prefix]
    push_cast
    linarith
  have hind : E.indicator (fun _ => (1 : ℝ)) ≤ T.indicator (fun _ => (1 : ℝ)) := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hsub hω)]
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hCE := condExp_mono (μ := μ) (m := m)
    ((integrable_const (1 : ℝ)).indicator hE) ((integrable_const (1 : ℝ)).indicator hT) (ae_of_all μ hind)
  exact hCE.trans ht

theorem exists_power_tail_cutoff (p K η : ℝ) (hp : 1 < p) (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ K * R ^ (1 - p) ≤ η := by
  have ht : Tendsto (fun R : ℝ => K * R ^ (1 - p)) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using
      (tendsto_rpow_neg_atTop (show 0 < p - 1 by linarith)).const_mul K
  obtain ⟨R, hR, hb⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (ht.eventually (gt_mem_nhds hη))).exists
  exact ⟨R, hR, hb.le⟩

theorem positive_drift_initial_high_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p C c η : ℝ)
    (hp : 1 < p) (hp2 : p ≤ 2) (hC : 0 ≤ C) (hc : 0 < c) (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (F : Filtration ℕ mΩ) (m : MeasurableSpace Ω) (hm : m ≤ F 0)
      (W : ℕ → Ω → ℝ),
      letI : MeasurableSpace Ω := mΩ;
      (∀ n, Measurable[F (n + 1)] (W n)) →
      (∀ n, positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|W n ω| ^ p))
        ≤ᵐ[μ] fun _ => ENNReal.ofReal C) →
      (∀ n, (fun _ => c) ≤ᵐ[μ] μ[W n | F n]) →
        μ[({ω | ∃ n : ℕ, (∑ j ∈ Finset.range n, W j ω) < c / 2 * n - (R + c / 2)}).indicator
          (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ] fun _ => η := by
  obtain ⟨K, hK, htail⟩ := positive_drift_smaller_initial_tail μ p C c hp hp2 hC hc
  obtain ⟨R, hR, hb⟩ := exists_power_tail_cutoff p K η hp hη
  refine ⟨R, hR, ?_⟩
  intro F m hm W
  letI : MeasurableSpace Ω := mΩ
  intro hW hmom hdrift
  exact (htail F m hm W hW hmom hdrift R hR).trans (ae_of_all μ fun _ => hb)

end GramCov.BlockLower
