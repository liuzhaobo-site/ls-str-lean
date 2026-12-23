import TAC.Arx12
open Real MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
set_option maxHeartbeats 8500000
set_option maxRecDepth 5000
universe u
-- main.tex 196–206 and 400–416. Uniform forms of the martingale and
-- block estimates. Choose every deterministic constant before the law.
namespace GramCov.LinearMartingale
theorem linear_martingale_tail12 (p C ε : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D : ℕ → Ω → ℝ),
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
  intro Ω mΩ μ inst F D hD hI hmean hmom R hR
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
namespace GramCov.BlockLower
theorem positive_drift_block_tail12 (p C c : ℝ)
    (hp : 1 < p) (hp2 : p ≤ 2) (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (W : ℕ → Ω → ℝ),
      (∀ n, Measurable[F (n + 1)] (W n)) →
      (∀ n, positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|W n ω| ^ p))
        ≤ᵐ[μ] fun _ => ENNReal.ofReal C) →
      (∀ n, (fun _ => c) ≤ᵐ[μ] μ[W n | F n]) →
      ∀ R : ℝ, 1 ≤ R →
        μ[({ω | ∃ n : ℕ, (∑ j ∈ Finset.range n, W j ω) < c / 2 * n - R}).indicator
          (fun _ => (1 : ℝ)) | F 0] ≤ᵐ[μ] fun _ => K * R ^ (1 - p) := by
  have hCd : 0 ≤ 2 * 2 ^ p * C := by positivity
  obtain ⟨K, hK, htail⟩ := GramCov.LinearMartingale.linear_martingale_tail12.{u}
    p (2 * 2 ^ p * C) (c / 2) hp hp2 hCd (by positivity)
  refine ⟨K, hK, ?_⟩
  intro Ω mΩ μ inst F W hW hmom hdrift R hR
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
  have ht := htail μ F D hD hDI hDm hDp R hR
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

theorem positive_drift_smaller_initial_tail12 (p C c : ℝ)
    (hp : 1 < p) (hp2 : p ≤ 2) (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (m : MeasurableSpace Ω) (hm : m ≤ F 0)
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
  obtain ⟨K, hK, htail⟩ := positive_drift_block_tail12.{u} p C' c hp hp2
    (hC.trans (le_max_left _ _)) hc
  refine ⟨K, hK, ?_⟩
  intro Ω mΩ μ inst F m hm W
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
  have ht := htail μ G U hU hUp hUd R hR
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

theorem positive_drift_initial_high_probability12 (p C c η : ℝ)
    (hp : 1 < p) (hp2 : p ≤ 2) (hC : 0 ≤ C) (hc : 0 < c) (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (m : MeasurableSpace Ω) (hm : m ≤ F 0)
      (W : ℕ → Ω → ℝ),
      letI : MeasurableSpace Ω := mΩ;
      (∀ n, Measurable[F (n + 1)] (W n)) →
      (∀ n, positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|W n ω| ^ p))
        ≤ᵐ[μ] fun _ => ENNReal.ofReal C) →
      (∀ n, (fun _ => c) ≤ᵐ[μ] μ[W n | F n]) →
        μ[({ω | ∃ n : ℕ, (∑ j ∈ Finset.range n, W j ω) < c / 2 * n - (R + c / 2)}).indicator
          (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ] fun _ => η := by
  obtain ⟨K, hK, htail⟩ := positive_drift_smaller_initial_tail12.{u} p C c hp hp2 hC hc
  obtain ⟨R, hR, hb⟩ := exists_power_tail_cutoff p K η hp hη
  refine ⟨R, hR, ?_⟩
  intro Ω mΩ μ inst F m hm W
  letI : MeasurableSpace Ω := mΩ
  intro hW hmom hdrift
  exact (htail μ F m hm W hW hmom hdrift R hR).trans (ae_of_all μ fun _ => hb)

end GramCov.BlockLower
namespace TAC.Blocks
open GramCov.BlockLower GramCov.AuxiliaryScore Matrix
theorem lower12 {p K B a : ℝ} (hp : 1 < p) (hk : 2*K ≤ B^(p-1))
    (hb : 0 < B) (ha : 0 < a) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (N : ℕ) (H : ℝ)
      (W Y : ℕ → Ω → ℝ),
      0 < N → 0 < H → (N:ℝ) ≤ 2*H →
      (∀ j, Measurable[F (dyadicTime N (j+1))] (Y j)) →
      (∀ j ω, 0 ≤ Y j ω) →
      (∀ j, Integrable (Y j) μ) →
      (∀ j, Integrable (fun ω => Y j ω ^ p) μ) →
      (∀ j, ∀ᵐ ω ∂μ, 1 ≤ μ[Y j | F (dyadicTime N j)] ω) →
      (∀ j, ∀ᵐ ω ∂μ, μ[fun x => Y j x ^ p | F (dyadicTime N j)] ω ≤ K) →
      (∀ j ω, a * Y j ω ≤ blockMass (fun t => if N ≤ t then (W t ω)^2 else 0) N j) →
      ∃ E : Set Ω, MeasurableSet E ∧
        (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ 1/8) ∧
        ∀ ω ∉ E, ∀ T : ℕ, (1/4)/Real.log 2 * Real.log (1+T/H) -
          (R+1/2+(1/4)/Real.log 2 * Real.log (1+2)) ≤
          a⁻¹ * ∑ t ∈ Finset.range T, if N ≤ t then (W t ω)^2 else 0 := by
  obtain ⟨R,hr,ht⟩ := positive_drift_initial_high_probability12.{u} 2 (B^2) (1/2) (1/8)
    (by norm_num) le_rfl (sq_nonneg _) (by norm_num) (by norm_num)
  refine ⟨R,hr,?_⟩
  intro Ω mΩ μ inst F N H W Y hn hh hnh hm hy hi hj hd hc hg
  let G := dyadicFiltration F N
  let X := fun j ω => min (Y j ω) B
  have hx (j) : Measurable[G (j+1)] (X j) := (hm j).min measurable_const
  have hmom (j) : positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|X j ω|^(2:ℝ)))
      ≤ᵐ[μ] fun _ => ENNReal.ofReal (B^2) := by
    apply positive_moment_le_of_integrals _ μ (F.le _) _
      _ (((continuous_abs.measurable.comp ((hx j).mono (G.le _) le_rfl)).pow_const _).ennreal_ofReal)
      measurable_const
    intro S hS
    apply lintegral_mono
    intro ω
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_two,Function.comp_apply,sq_abs]
    exact pow_le_pow_left₀ (le_min (hy j ω) hb.le) (min_le_right _ _) _
  have h := ht μ G _ (dyadic_filtration_initial_le F N) X hx hmom
    (fun j => clip_drift μ _ (Y j) p K B hp hb hk (hy j) (hi j) (hj j) (hd j) (hc j))
  refine ⟨_,?_,h,?_⟩
  · rw [Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt (Finset.measurable_sum _ fun j _ =>
      (hx j).mono (G.le _) le_rfl) measurable_const
  intro ω hω T
  let e := fun t => if N ≤ t then (W t ω)^2 else 0
  have he (t) : 0 ≤ e t := by unfold e; split <;> positivity
  have hu (n : ℕ) : 1/4 * n - (R+1/4) ≤ ∑ j ∈ Finset.range n, blockMass (fun t => a⁻¹*e t) N j := by
    have hv : (1/2:ℝ)/2 * n - (R+1/2/2) ≤ ∑ j ∈ Finset.range n, X j ω :=
      le_of_not_gt (fun hz => hω ⟨n,hz⟩)
    refine le_trans (by linarith : 1/4 * (n:ℝ) - (R+1/4) ≤ ∑ j ∈ Finset.range n, X j ω) ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [blockMass,← Finset.mul_sum]
    exact (min_le_left _ _).trans ((le_inv_mul_iff₀ ha).mpr (hg j ω))
  have hl := actual_energy_log_lower (fun t => a⁻¹*e t) (fun t => mul_nonneg (by positivity) (he t))
    N hn (1/4) (R+1/4) H 2 (by norm_num) (by linarith) hh (by norm_num) hnh hu T
  rw [← Finset.mul_sum,show R+1/4+1/4 = R+1/2 by ring] at hl
  exact hl

theorem stopped_lower12 (p K B a : ℝ) (hp : 1 < p) (hk : 2*K ≤ B^(p-1))
    (hb : 0 < B) (ha : 0 < a) :
    let b := (1/4)/Real.log 2
    let c := min (1/3) (a*b)
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m) (N : ℕ) (L : ℝ)
      (W Y : ℕ → Ω → ℝ),
      0 < N → 0 ≤ L → (N:ℝ) ≤ 2*exp L → R+1/2+b*log (1+2) ≤ b*L →
      (∀ j, Measurable[F (dyadicTime N (j+1))] (Y j)) →
      (∀ j ω, 0 ≤ Y j ω) →
      (∀ j, Integrable (Y j) μ) →
      (∀ j, Integrable (fun ω => Y j ω ^ p) μ) →
      (∀ j, ∀ᵐ ω ∂μ, 1 ≤ μ[Y j | F (dyadicTime N j)] ω) →
      (∀ j, ∀ᵐ ω ∂μ, μ[fun x => Y j x ^ p | F (dyadicTime N j)] ω ≤ K) →
      (∀ j ω, a * Y j ω ≤ blockMass (fun t => if N ≤ t then (W t ω)^2 else 0) N j) →
      ∃ E : Set Ω, MeasurableSet E ∧
        (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ 1/8) ∧
        ∀ ω ∉ E, ∀ T : ℕ,
        let ℓ := (⌊L+log (1+(T:ℝ))⌋₊:ℝ)
        let I := (Finset.range T).filter (fun i => N ≤ i)
        ∀ (Z X : ℕ → ℝ) (C D δ : ℝ), 4*δ^2*D ≤ c →
        (∀ i ∈ I, |W i ω| ≤ C*|Z i| + δ*X i) →
        (∑ i ∈ I, (X i)^2) ≤ D*ℓ →
        c/2*ℓ ≤ L + 2*C^2*∑ i ∈ Finset.range T, (Z i)^2 := by
  intro b c
  obtain ⟨R,hr,hu⟩ := lower12.{u} hp hk hb ha
  refine ⟨R,hr,?_⟩
  intro Ω m μ inst F N L W Y hn hl hN hd hm hy hi hj h1 h2 h3
  obtain ⟨E,he,hpr,h⟩ := hu μ F N (exp L) W Y hn (exp_pos _) hN hm hy hi hj h1 h2 h3
  refine ⟨E,he,hpr,?_⟩
  intro ω hω T ℓ I Z X C D δ hs hx hx'
  have hh := clock L a b _ _ ha (by unfold b; positivity) hl hd
    (Finset.sum_nonneg fun i _ => by split <;> positivity) T (h ω hω T)
  rw [← Finset.sum_filter] at hh
  exact (Arx.cumulative_noise I (fun i => W i ω) Z X c C D L ℓ δ (by unfold ℓ; positivity)
    hh hx hx' hs).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _))
      (by positivity)))

theorem pointwise_lower12 (p K B σ : ℝ) (hp : 1 < p) (hk : 2*K ≤ B^(p-1))
    (hb : 0 < B) (hK : 0 ≤ K) (hs : 0 < σ^2) :
    let a := σ^4/32
    let b := (1/4)/Real.log 2
    let c := min (1/3) (a*b)
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m) (N : ℕ) (L : ℝ)
      (W : ℕ → Ω → ℝ) (V : ℕ → ℕ → Ω → ℝ),
      4 ≤ N → 0 ≤ L → (N:ℝ) ≤ 2*exp L → R+1/2+b*log (1+2) ≤ b*L →
      (∀ t, Measurable[F t] (W t)) →
      (∀ j t, Measurable[F (dyadicTime N j)] (V j t)) →
      (∀ j t ω, 0 < V j t ω) →
      (∀ j, let n := dyadicTime N j
        ∀ t ∈ Finset.Ico ((3*n+1)/2) (2*n+1),
        (∀ ω, σ^4*((t:ℝ)-n-1) ≤ (t:ℝ)^2 * V j t ω) ∧
        (positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal ((W t ω)^2))
          =ᵐ[μ] fun ω => ENNReal.ofReal (V j t ω)) ∧
        (positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (((W t ω)^2)^p))
          ≤ᵐ[μ] fun ω => ENNReal.ofReal (K*(V j t ω)^p))) →
      ∃ E : Set Ω, MeasurableSet E ∧
        (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ 1/8) ∧
        ∀ ω ∉ E, ∀ T : ℕ,
        let ℓ := (⌊L+log (1+(T:ℝ))⌋₊:ℝ)
        let I := (Finset.range T).filter (fun i => N ≤ i)
        ∀ (Z X : ℕ → ℝ) (C D δ : ℝ), 4*δ^2*D ≤ c →
        (∀ i ∈ I, |W i ω| ≤ C*|Z i| + δ*X i) →
        (∑ i ∈ I, (X i)^2) ≤ D*ℓ →
        c/2*ℓ ≤ L + 2*C^2*∑ i ∈ Finset.range T, (Z i)^2 := by
  intro a b c
  have ha : 0 < a := by unfold a; rw [show σ^4 = (σ^2)^2 by ring]; positivity
  obtain ⟨R,hR,H⟩ := stopped_lower12.{u} p K B a hp hk hb ha
  refine ⟨R,hR,?_⟩
  intro Ω m μ inst F N L W V hn hl hN hd hw hv hpos h
  let n := dyadicTime N
  let I := fun j => Finset.Ico ((3*n j+1)/2) (2*n j+1)
  let S := fun j ω => ∑ t ∈ I j,V j t ω
  let T := fun j ω => ∑ t ∈ I j,(W t ω)^2
  let Y := fun j ω => T j ω / S j ω
  have hN' (j) : N ≤ n j := dyadic_time_initial_le N j
  have hs' (j ω) : a ≤ S j ω := variance_sum (n j) (hn.trans (hN' j)) σ _
    (fun i hi => (h j i hi).1 ω)
  have hs0 (j ω) : 0 < S j ω := ha.trans_le (hs' j ω)
  have hu (j) := normalize_block μ (GramCov.shiftedFiltration F (n j)) (F.le (n j)) (I j)
    (fun i ω => W i ω ^ 2) (V j) p K hp hK
    (fun i => ((hw i).mono (F.le _) le_rfl).pow_const 2) (hv j) (fun _ _ => sq_nonneg _)
    (hpos j) (hs0 j) (fun i hi => (h j i hi).2.1) (fun i hi => (h j i hi).2.2)
  refine H μ F N L W Y (by omega) hl hN hd ?_ ?_ (fun j => (hu j).1) (fun j => (hu j).2.1)
    (fun j => (hu j).2.2.1) (fun j => (hu j).2.2.2) ?_
  · intro j
    rw [dyadic_time_succ]
    apply Measurable.div
    · apply Finset.measurable_sum
      intro t ht
      exact ((hw t).mono (F.mono (Nat.le_of_lt_succ (Finset.mem_Ico.mp ht).2)) le_rfl).pow_const 2
    · exact Finset.measurable_sum _ fun t _ => (hv j t).mono (F.mono (by omega)) le_rfl
  · exact fun j ω => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hs0 j ω).le
  · intro j ω
    have he : blockMass (fun t => if N ≤ t then (W t ω)^2 else 0) N j = T j ω := by
      rw [blockMass,dyadic_time_succ]
      refine Finset.sum_congr rfl fun t ht => if_pos ?_
      have := (Finset.mem_Ico.mp ht).1
      have := hN' j
      omega
    rw [he]
    unfold Y
    rw [← mul_div_assoc,div_le_iff₀ (hs0 j ω),mul_comm a]
    exact mul_le_mul_of_nonneg_left (hs' j ω) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem physical_lower12 (p K σ : ℝ) (hp : 2 < p) (hK : 0 ≤ K) (hs : 0 < σ^2) :
    let b := (1/4)/Real.log 2
    let c := min (1/3) (σ^4/32*b)
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m) (N : ℕ) (L : ℝ)
      (w : ℕ → Ω → ℝ) {d : ℕ} (z v : ℕ → Ω → Vec d) (a : Ω → Vec d),
      let W := fun t ω => (v t ω ⬝ᵥ a ω + ∑ i ∈ Finset.range t,
       (v t ω ⬝ᵥ z i ω + if i = 0 then 0 else w (i-1) ω)*w i ω)/(t:ℝ)
      4 ≤ N → 0 ≤ L → (N:ℝ) ≤ 2*exp L → R+1/2+b*log (1+2) ≤ b*L →
      (∀ i, Measurable[F (i+1)] (w i)) →
      (∀ i, Measurable[F 0] (z i)) → (∀ i, Measurable[F 0] (v i)) → Measurable[F 0] a →
      (∀ i, μ[w i|F i] =ᵐ[μ] fun _ => 0) →
      (∀ i, μ[fun ω => w i ω*w i ω | F i] =ᵐ[μ] fun _ => σ^2) →
      (∀ j, positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (|w j ω|^p)) ≤ᵐ[μ]
        fun _ => ENNReal.ofReal K) →
      ∃ E : Set Ω, MeasurableSet E ∧
        (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ 1/8) ∧
        ∀ ω ∉ E, ∀ T : ℕ,
        let ℓ := (⌊L+log (1+(T:ℝ))⌋₊:ℝ)
        let I := (Finset.range T).filter (fun i => N ≤ i)
        ∀ (Z X : ℕ → ℝ) (C D δ : ℝ), 4*δ^2*D ≤ c →
        (∀ i ∈ I, |W i ω| ≤ C*|Z i| + δ*X i) →
        (∑ i ∈ I, (X i)^2) ≤ D*ℓ →
        c/2*ℓ ≤ L + 2*C^2*∑ i ∈ Finset.range T, (Z i)^2 := by
  intro b c
  let C := maximalConstant p (σ^2) K
  let D := (2 * taylorConstant p * ((1+2*taylorConstant p) ^ (p-2)+1)) * (K*K)
  let J := 2^p*(1 + 2^p*(C*(1/σ^2)^(p/2)+D*(3/(σ^2)^2)^(p/2)))
  have hc : 0 ≤ C := (maximal_constant_pos hp hs.le hK).le
  have hd : 0 ≤ D := by have := taylor_constant_pos p hp; unfold D; positivity
  have hj : 0 ≤ J := by unfold J; positivity
  have hq : 1 < p/2 := by linarith
  obtain ⟨B,hb,hb'⟩ := exists_power_tail_cutoff (p/2) (2*J) 1 hq (by norm_num)
  have hb0 : 0 < B := by linarith
  rw [← neg_sub,Real.rpow_neg hb0.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at hb'
  obtain ⟨R,hR,H⟩ := pointwise_lower12.{u} (p/2) J B σ hq hb' hb0 hj hs
  refine ⟨R,hR,?_⟩
  intro Ω m μ inst F N L w d z v a W hn hl hN hL hw hz hv ha hm hvar hhigh
  have hw2 := GramCov.innovation_memLp_of_positive_variance μ F w _ hs
    (fun i => (hw i).stronglyMeasurable) hvar
  have hs2 (i) : positiveConditionalMoment (F i) μ (fun ω => ENNReal.ofReal (w i ω^2)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2) := by
    filter_upwards [positive_conditional_ofReal (F i) (F.le _) _
      (((hw i).mono (F.le _) le_rfl).pow_const 2) (fun _ => sq_nonneg _) (hw2 i).integrable_sq,
      hvar i] with ω h1 h2
    rw [h1,show (fun x => w i x ^ 2) = (fun x => w i x * w i x) by funext; ring,h2]
  let U := fun n t ω => v t ω ⬝ᵥ a ω + ∑ i ∈ Finset.range n,
       (v t ω ⬝ᵥ z i ω + if i = 0 then 0 else w (i-1) ω)*w i ω
  let r := fun n t j ω => v t ω ⬝ᵥ z (n+j) ω + if j = 0 ∧ n ≠ 0 then w (n-1) ω else 0
  let V := fun n t ω => (U n t ω)^2 + σ^2 * ∑ i ∈ Finset.range (t-n),
    ((r n t i ω)^2 + if i = 0 then 0 else σ^2)
  let Y := fun j t ω => if dyadicTime N j + 2 ≤ t then
    ((t:ℝ)^2)⁻¹ * V (dyadicTime N j) t ω else 1
  have split' (n t) := score_split F w z (v t) a hw hz (hv t) ha n
  have hc' (n t : ℕ) (h : n+2 ≤ t) (ω : Ω) :=
    test_compare p (σ^2) C D hp hs hc hd (t-n) (by omega) (fun i => r n t i ω) (U n t ω)
  have hy (n t : ℕ) (h : n+2 ≤ t) (ω : Ω) :
      σ^4*((t:ℝ)-n-1) ≤ V n t ω := by
    have ht := (hc' n t h ω).1
    rw [Nat.cast_sub (by omega : n ≤ t),show (σ^2)^2 = σ^4 by ring] at ht
    exact ht
  refine H μ F N L W Y hn hl hN hL (fun t => (split' t t).1.div_const _) ?_ ?_ ?_
  · intro j t
    unfold Y
    by_cases h : dyadicTime N j + 2 ≤ t
    · simp only [if_pos h]
      refine measurable_const.mul (((split' _ t).1.pow_const 2).add (measurable_const.mul ?_))
      exact Finset.measurable_sum _ fun i _ =>
        (((split' _ t).2.1 i).pow_const 2).add measurable_const
    · simp [h]
  · intro j t ω
    unfold Y
    split
    · rename_i h
      have ht : (dyadicTime N j:ℝ)+2 ≤ t := by exact_mod_cast h
      have h0 : 0 < V (dyadicTime N j) t ω := lt_of_lt_of_le
        (mul_pos (show 0 < σ^4 by rw [show σ^4 = (σ^2)^2 by ring]; positivity) (by linarith)) (hy _ _ h ω)
      have : 0 < t := by omega
      positivity
    · norm_num
  intro j n t ht
  have hn' : 4 ≤ n := hn.trans (dyadic_time_initial_le N j)
  have hh : n+2 ≤ t := by have := (Finset.mem_Ico.mp ht).1; omega
  have ht0 : 0 < t := by omega
  let A := ((t:ℝ)^2)⁻¹
  have hA : 0 < A := by unfold A; positivity
  have hY (ω) : Y j t ω = A * V n t ω := if_pos hh
  refine ⟨fun ω => ?_,?_⟩
  · rw [hY,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    exact hy n t hh ω
  let G := GramCov.shiftedFiltration F n
  let f := fun i => w (n+i)
  have hf (i) : Measurable[G (i+1)] (f i) := by
    simpa only [G,GramCov.shiftedFiltration,f,Nat.add_assoc] using hw (n+i)
  have ht1 := test_finite μ G f (r n t) (U n t) hf (split' n t).2.1 (split' n t).1
    (fun i => hm (n+i)) _ hs (fun i => hvar (n+i)) (t-n)
  have ht2 := test_power μ G f (r n t) (U n t) hf (split' n t).2.1 (split' n t).1
    (fun i => hm (n+i)) p (σ^2) K hp hs.le hK (fun i => hs2 (n+i)) (fun i => hhigh (n+i)) (t-n)
  have he (ω) : U n t ω + ∑ i ∈ Finset.range (t-n),
      (r n t i ω + if i = 0 then 0 else f (i-1) ω)*f i ω = U t t ω := by
    have h := (split' n t).2.2 (t-n) ω
    rw [Nat.add_sub_of_le (by omega : n ≤ t)] at h
    exact h.symm
  simp_rw [he] at ht1 ht2
  have hu : Measurable (U t t) := (split' t t).1.mono (F.le _) le_rfl
  have he1 (ω) : (W t ω)^2 = A*(U t t ω)^2 := by
    change (U t t ω / (t:ℝ))^2 = _
    rw [div_pow,inv_mul_eq_div]
  simp_rw [he1,hY,ENNReal.ofReal_mul hA.le,Real.mul_rpow hA.le (sq_nonneg _),
    square_half_power,ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]
  constructor
  · exact (positive_moment_pullout (F n) μ (F.le n) _ _
      (hu.pow_const 2).ennreal_ofReal measurable_const).trans
        (ht1.mono fun ω h => congrArg (fun x => ENNReal.ofReal A*x) h)
  · filter_upwards [positive_moment_pullout (F n) μ (F.le n) _
      (fun _ => ENNReal.ofReal (A^(p/2)))
      ((continuous_abs.measurable.comp hu).pow_const p).ennreal_ofReal measurable_const,
      ht2] with ω h1 h2
    simp only [Function.comp_apply] at h1
    rw [h1]
    refine (mul_le_mul_left' h2 _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]
    apply ENNReal.ofReal_le_ofReal
    have hV : 0 ≤ V n t ω := le_trans (mul_nonneg (by positivity) (by have : (n:ℝ)+2 ≤ t := (by exact_mod_cast hh); linarith)) (hy n t hh ω)
    rw [Real.mul_rpow hA.le hV,mul_left_comm J]
    exact mul_le_mul_of_nonneg_left (hc' n t hh ω).2 (by positivity)

theorem raw_lower12 (p K σ : ℝ) (hp : 2 < p) (hK : 0 ≤ K) (hs : 0 < σ^2) :
    let b := (1/4)/Real.log 2
    let c := min (1/3) (σ^4/32*b)
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m) (N : ℕ) (L : ℝ)
      (w : ℕ → Ω → ℝ) {d : ℕ} (z v : ℕ → Ω → Vec d) (a : Ω → Vec d),
      let W := fun t ω => (v t ω ⬝ᵥ a ω + ∑ i ∈ Finset.range t,
       (v t ω ⬝ᵥ z i ω + if i = 0 then 0 else w (i-1) ω)*w i ω)/(t:ℝ)
      4 ≤ N → 0 ≤ L → (N:ℝ) ≤ 2*exp L → R+1/2+b*log (1+2) ≤ b*L →
      (∀ i, Measurable[F (i+1)] (w i)) →
      (∀ i, Measurable[F 0] (z i)) → (∀ i, Measurable[F 0] (v i)) → Measurable[F 0] a →
      (∀ i, μ[w i|F i] =ᵐ[μ] fun _ => 0) →
      (∀ i, μ[fun ω => w i ω*w i ω | F i] =ᵐ[μ] fun _ => σ^2) →
      (∀ j, positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (|w j ω|^p)) ≤ᵐ[μ]
        fun _ => ENNReal.ofReal K) →
      ∃ E : Set Ω, MeasurableSet E ∧
        (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ 1/8) ∧
        ∀ ω ∉ E, ∀ T : ℕ,
        let ℓ := (⌊L+log (1+(T:ℝ))⌋₊:ℝ)
        let I := (Finset.range T).filter (fun i => N ≤ i)
        c/4*ℓ ≤ L + ∑ i ∈ I, (W i ω)^2 := by
  intro b c
  obtain ⟨R,hr,h⟩ := physical_lower12.{u} p K σ hp hK hs
  refine ⟨R,hr,?_⟩
  intro Ω m μ inst F N L w d z v a W hn hl hN hL hw hz hv ha hm hvar hhigh
  obtain ⟨E,he,hp',hu⟩ := h μ F N L w z v a hn hl hN hL hw hz hv ha hm hvar hhigh
  refine ⟨E,he,hp',?_⟩
  intro ω hω T ℓ I
  let Z := fun i => if N ≤ i then W i ω else 0
  have hc : 4*(0:ℝ)^2*0 ≤ c := by
    simp only [mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
    unfold c b
    positivity
  have ht := hu ω hω T Z (fun _ => 0) 1 0 0 hc (by
    intro i hi
    change |W i ω| ≤ 1*|Z i| + 0*0
    simp [Z,(Finset.mem_filter.mp hi).2]) (by simp)
  have heq : (∑ i ∈ Finset.range T,Z i^2) = ∑ i ∈ I,(W i ω)^2 := by
    unfold I
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by unfold Z; split <;> simp
  change c/2*ℓ ≤ L + 2*1^2*∑ i ∈ Finset.range T,Z i^2 at ht
  rw [heq] at ht
  linarith

end TAC.Blocks
namespace TAC.Blocks
open Matrix
-- main.tex 400–416. Threshold independent of the original probability space.
theorem localized_mass12 (σ s : ℝ) (hs : 2<s) (hσ : 0<σ^2) (k : ℕ) :
    let b := (1/4)/log 2
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (w : ℕ → Ω → ℝ)
    (hw : ∀ i, Measurable[F (i+1)] (w i))
    (hm : ∀ i, μ[w i|F i] =ᵐ[μ] fun _ => 0)
    (hv : ∀ i, positiveConditionalMoment (F i) μ (fun ω => ENNReal.ofReal (w i ω^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)),
    ∀ (n N : ℕ) (L : ℝ) {d : ℕ} (z v : ℕ → Ω → Vec d) (a : Ω → Vec d),
      4 ≤ N → 0 ≤ L → (N:ℝ) ≤ 2*exp L → R+1/2+b*log (1+2) ≤ b*L →
      (∀ i, Measurable[F n] (z i)) → (∀ i, Measurable[F n] (v i)) → Measurable[F n] a →
      ∃ B : Set Ω, MeasurableSet B ∧
        (∀ᵐ ω ∂μ, 7/8 ≤ μ[B.indicator (fun _ => (1:ℝ)) | F n] ω) ∧
        ∀ ω ∈ B, ω ∈ momentLocalization μ F w s k →
          mass σ L N (score (fun i => z i ω) (fun i => v i ω) (a ω) (fun i => w (n+i) ω)) := by
  intro b
  let K := max (k:ℝ) (|σ|^s)
  obtain ⟨R,hR,hu⟩ := raw_lower12.{u} s K σ hs ((Nat.cast_nonneg _).trans (le_max_left _ _)) hσ
  refine ⟨R,hR,?_⟩
  intro Ω m μ inst F w hw hm hv
  letI : IsProbabilityMeasure (signPathMeasure σ) := sign_path_probability σ
  let ρ := μ.prod (signPathMeasure σ)
  intro n N L d z v a hn hl hN hL hz hvm ha
  let H := productFiltration F signFiltration
  let G := GramCov.shiftedFiltration H n
  let wf := fun i => continuedNoise μ F w s n (ENNReal.ofReal (k:ℝ)) (n+i)
  have hdata := GramCov.GlobalActual.source_continued_noise_data_from_original_variance μ F w hw σ s hσ hm hv n k
  have hmeas (i) : Measurable[G (i+1)] (wf i) := by
    simpa only [G,H,wf,GramCov.shiftedFiltration,Nat.add_assoc] using hdata.1 (n+i)
  have hf : @Measurable (Ω × (ℕ → ℝ)) Ω (G 0) (F n) Prod.fst := by
    simpa only [G,H,GramCov.shiftedFiltration,Nat.add_zero,productFiltration] using
      (@measurable_fst Ω (ℕ → ℝ) (F n) (signFiltration n))
  obtain ⟨E,he,pe,ae⟩ := hu ρ G N L wf (fun i x => z i x.1) (fun i x => v i x.1)
    (fun x => a x.1) hn hl hN hL hmeas (fun i => (hz i).comp hf) (fun i => (hvm i).comp hf)
    (ha.comp hf) (fun i => hdata.2.1 (n+i)) (fun i => by
      simp only [← sq]; exact hdata.2.2.1 (n+i)) (fun i => hdata.2.2.2.1 (n+i) (Nat.le_add_right _ _))
  let B := (momentLocalization μ F w s k)ᶜ ∪ {ω | mass σ L N
    (score (fun i => z i ω) (fun i => v i ω) (a ω) (fun i => w (n+i) ω))}
  have hB : MeasurableSet B := ((iSup_le F.le) _ (moment_localization_measurable μ F w s k)).compl.union
    (mass_measurable z v a (fun i => w (n+i)) (fun i => (hz i).mono (F.le _) le_rfl)
      (fun i => (hvm i).mono (F.le _) le_rfl) (ha.mono (F.le _) le_rfl)
      (fun i => (hw _).mono (F.le _) le_rfl) σ L N)
  refine ⟨B,hB,?_,fun _ h h' => h.resolve_left (not_not.mpr h')⟩
  have hp : (fun _ => (1:ℝ)-1/8) ≤ᵐ[ρ] ρ[Eᶜ.indicator (fun _ => (1:ℝ)) | G 0] := by
    filter_upwards [pe,conditional_complement (G 0) ρ (G.le _) E he] with x hx hy
    rw [hy]; linarith
  have ht := BurstWindow.coupled_conditional_success_lower μ (signPathMeasure σ) F signFiltration n
    Set.univ B Eᶜ MeasurableSet.univ hB he.compl (1/8) hp (by
      intro x _ hx
      by_cases h : x.1 ∈ momentLocalization μ F w s k
      · right
        have hw' : (fun i => w (n+i) x.1) = (fun i => wf i x) :=
          funext fun i => (congrFun (hdata.2.2.2.2 x.1 h x.2) (n+i)).symm
        simp only [Set.mem_setOf_eq,hw']
        exact ae x hx
      · exact Or.inl h)
  simpa only [Set.compl_univ,Set.indicator_empty,condExp_const (F.le n),condExp_zero,Pi.zero_apply,sub_zero,
    show (1:ℝ)-1/8=7/8 by norm_num] using ht
end TAC.Blocks

namespace TAC
open Matrix Paper002.Moment.BurstWindow
open scoped MatrixOrder
variable (p q : ℕ) (θ : Vec (p+(q+1)))
-- main.tex 400–416, 521–530.
theorem joint_test12 (hp : 0 < p) (ν σ : ℝ) (k : ℕ) (hs : 2 < ν) (hσ : 0 < σ^2) :
    let b := (1/4)/log 2
    ∃ c R : ℝ, 0<c ∧ 0≤R ∧ ∀ δ : ℝ, 0<δ → δ≤1 → ∃ J H : ℝ, 1≤J ∧ 1≤H ∧
    ∀ {Ω : Type u} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r w : ℕ → Ω → ℝ)
    (hr : ∀ i, Measurable (r i)) (hw : ∀ i, Measurable (w i))
    (s : ClosedState p q),
    let F := fullReferenceFiltration r w hr hw
    (∀ i, μ[w i | F i] =ᵐ[μ] fun _ => 0) →
    (∀ i, positiveConditionalMoment (F i) μ (fun ω => ENNReal.ofReal (w i ω^2))
        =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
    ∀ (n N : ℕ) (L : ℝ), 4 ≤ N → J ≤ L → (N:ℝ) ≤ 2*exp L → H+1/2+b*log (1+2) ≤ b*L →
    ∃ B : Set Ω, MeasurableSet B ∧
      (∀ᵐ ω ∂μ, 17/24 ≤ μ[B.indicator (fun _ => (1:ℝ)) | F n] ω) ∧
      ∀ ω ∈ B, ω ∈ levels μ r w hr hw ν k →
        let st := closedRun p q θ s (fun i => r i ω) (fun i => w i ω) n
        let y := fun i => r (n+i) ω
        let x := fun i => w (n+i) ω
        window_test p q θ st y x c R δ ∧
        (∀ t, |∑ j ∈ Finset.range t, (x j^2-σ^2)| ≤ δ^2*(L+t)) ∧
        ∃ v, optimal9 p q θ v ∧ Blocks.mass σ L N (test9 p q θ st y x L v) := by
  intro b
  obtain ⟨c,R,hc,hR,hw0⟩ := joint_window.{u} p q θ hp ν σ k hs hσ
  refine ⟨c,R,hc,hR,?_⟩
  intro δ hd hd1
  obtain ⟨J,hJ,hwin⟩ := hw0 δ hd hd1
  obtain ⟨H,hH,hMass⟩ := Blocks.localized_mass12.{u} σ ν hs hσ k
  obtain ⟨v,hvm,hopt⟩ := Blocks.physical_minimum p q hp θ
  refine ⟨J,H,hJ,hH,?_⟩
  intro Ω m μ inst r w hr hw s F hm hv
  have hM := hMass μ F w (full_reference_innovation_measurable r w hr hw) hm hv
  intro n N L hn hl hN hL
  let st := fun ω => closedRun p q θ s (fun i => r i ω) (fun i => w i ω) n
  have hst : Measurable[F n] st := closed_run_adapted p q θ s r w hr hw n
  have hz := @known_rows p q θ Ω (F n) st (fun i => r (n+i)) hst
    (fun i => full_reference_measurable r w hr hw _ n) L
  have ha : Measurable[F n] (fun ω => (st ω).1.2 *ᵥ ((st ω).1.1 - θ)) := by
    letI : MeasurableSpace Ω := F n
    exact measurable_matrix_mulVec _ _ _ hst.fst.snd (hst.fst.fst.sub measurable_const)
  obtain ⟨A,ha',pa,ea⟩ := hM n N L _ _ _ hn (by linarith) hN hL hz.1
    (fun j => hvm.comp (hz.2 j)) ha
  obtain ⟨C,hc',pc,ec⟩ := hwin μ r w hr hw s n hm hv
  refine ⟨A ∩ C,ha'.inter hc',?_,?_⟩
  · have h := GramCov.PredictableClock.conditional_intersection_lower (F n) μ (F.le _) A C ha' hc'
      (1/8) (1/6) (by norm_num; exact pa) (by norm_num; exact pc)
    norm_num at h
    exact h
  intro ω hω hg
  obtain ⟨h1,h2⟩ := ec ω hω.2 hg
  exact ⟨h1,h2 L hl,v,hopt,ea ω hω.1 (fun j => (hg j).2)⟩
end TAC
namespace TAC
open Matrix GramCov GramCov.NoiseSquare Paper002.Moment.BurstWindow
open scoped MatrixOrder
-- main.tex 358–376. Apply the prefix test on the original filtration, at any restart.
theorem restart_score12 {d : ℕ}
    (σ ν K δ : ℝ) (hs : 2<ν) (hk : 0 ≤ K) (hd : 0 < δ) (k : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (F : Filtration ℕ m) (w : ℕ → Ω → ℝ)
      (hw : ∀ j, Measurable[F (j+1)] (w j))
    (hm : ∀ i, μ[w i | F i] =ᵐ[μ] fun _ => 0)
    (hv : ∀ i, positiveConditionalMoment (F i) μ (fun x => ENNReal.ofReal (w i x^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)),
    ∀ (n : ℕ) (L : ℝ), H ≤ L →
    ∀ (B : ℕ → Ω → Mat d) (v : ℕ → Ω → Vec d),
    (∀ t, Measurable[F n] (B t)) → (∀ t x, (B t x).PosDef) →
    (∀ x, Monotone (fun t => B t x)) → (∀ j, Measurable[F (n+j)] (v j)) →
    (∀ x, L • (1:Mat d) ≤ B 0 x) →
    (∀ t x, B t x ≤ B 0 x + (L*(t:ℝ)) • (1:Mat d)) →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ x ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F n] x ≤ 1/16) ∧
      ∀ x ∉ E, x ∈ momentLocalization μ F w ν k → ∀ t,
        (∀ j < t, (∑ i ∈ Finset.range (j+1), vecMulVec (v i x) (v i x)) ≤ K • B (j+1) x) →
        ‖WithLp.toLp 2 (inverseSqrt (B t x) *ᵥ (∑ i ∈ Finset.range t, w (n+i) x • v i x))‖ ≤
          δ^2/4*Real.sqrt (clock9 L t) := by
  let R := Real.sqrt (2*(1+(d:ℝ)/Real.log 2))
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hr : 0 < R := by unfold R; positivity
  let ε := δ^2/4/R
  have he : 0 < ε := by unfold ε; positivity
  let V := vectorConstant d ν (σ^2) k * (d:ℝ)^(ν/2)
  let C := |V*2^(ν/2)/ε^ν*K^(ν/2)|
  have ht : Tendsto (fun x : ℝ => C*((1+1/(ν/2-1))*x^(1-ν/2))) atTop (𝓝 0) := by
    simpa [neg_sub] using (((tendsto_rpow_neg_atTop (by linarith : 0 < ν/2-1)).const_mul
      (1+1/(ν/2-1))).const_mul C)
  obtain ⟨H,hH⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16)))
  refine ⟨max 1 H,le_max_left _ _,?_⟩
  intro Ω m μ inst F w hw hm hv n L hL B v hB hp hmono hvm hl hu
  let U := fun i => {x | positiveConditionalMoment (F i) μ (fun y => ENNReal.ofReal (|w i y|^ν)) x ≤ ENNReal.ofReal (k:ℝ)}
  let z := fun j => (U (n+(j-1))).indicator (w (n+(j-1)))
  obtain ⟨hz,hmz,hvz,hkz⟩ := mask11 μ F w hw σ ν k hs hm hv
  have hl' := (max_le_iff.mp hL).1
  obtain ⟨E,hE,pe,ee⟩ := score_before μ (restartedFiltration F n) B hB hp hmono v hvm z
    (fun j => hz (n+j)) K ν (σ^2) k ε L hk hs (sq_nonneg _) (Nat.cast_nonneg _) he hl'
    (fun j => hmz (n+j)) (fun j => hvz (n+j)) (fun j => hkz (n+j)) L (by linarith) le_rfl hl hu
  refine ⟨E,hE,?_,?_⟩
  · filter_upwards [pe] with x hx
    exact hx.trans (hH L (max_le_iff.mp hL).2).le
  intro x hx hg t h
  have hz' : predictableSum v z t x = ∑ i ∈ Finset.range t, w (n+i) x • v i x := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun a : ℝ => a • v i x) (Set.indicator_of_mem (show x ∈ U (n+i) from hg _) _)
  have h0 := ee x hx t h
  rw [hz',show ε*R = δ^2/4 from div_mul_cancel₀ _ hr.ne'] at h0
  exact h0
-- main.tex 358–376. The upper envelope is needed only on the tested path.
theorem local_score12 {d : ℕ}
    (σ ν K δ : ℝ) (hs : 2<ν) (hk : 0 ≤ K) (hd : 0 < δ) (k : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (F : Filtration ℕ m) (w : ℕ → Ω → ℝ)
      (hw : ∀ j, Measurable[F (j+1)] (w j))
    (hm : ∀ i, μ[w i | F i] =ᵐ[μ] fun _ => 0)
    (hv : ∀ i, positiveConditionalMoment (F i) μ (fun x => ENNReal.ofReal (w i x^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)),
    ∀ (n : ℕ) (L : ℝ), H ≤ L →
    ∀ (B : ℕ → Ω → Mat d) (v : ℕ → Ω → Vec d),
    (∀ t, Measurable[F n] (B t)) → (∀ t x, (B t x).PosDef) →
    (∀ x, Monotone (fun t => B t x)) → (∀ j, Measurable[F (n+j)] (v j)) →
    (∀ x, L • (1:Mat d) ≤ B 0 x) →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ x ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F n] x ≤ 1/16) ∧
      ∀ x ∉ E, x ∈ momentLocalization μ F w ν k →
        (∀ t, B t x ≤ B 0 x + (L*(t:ℝ)) • (1:Mat d)) → ∀ t,
        (∀ j < t, (∑ i ∈ Finset.range (j+1), vecMulVec (v i x) (v i x)) ≤ K • B (j+1) x) →
        ‖WithLp.toLp 2 (inverseSqrt (B t x) *ᵥ (∑ i ∈ Finset.range t, w (n+i) x • v i x))‖ ≤
          δ^2/4*Real.sqrt (clock9 L t) := by
  obtain ⟨H,hH,hh⟩ := restart_score12.{u} (d:=d) σ ν K δ hs hk hd k
  refine ⟨H,hH,?_⟩
  intro Ω m μ inst F w hw hm hv n L hL B v hB hp hmono hvm hl
  let U := {x | ∀ t, B t x ≤ B 0 x + (L*(t:ℝ)) • (1:Mat d)}
  have hu : MeasurableSet[F n] U := by
    letI : MeasurableSpace Ω := F n
    letI : MeasurableAdd₂ (Mat d) := inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
    unfold U
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun t => GramCov.Nonexit.finite_matrix_order_event_measurable _ _
      (hB t) ((hB 0).add measurable_const)
  classical
  let A := fun t => U.piecewise (B t) (B 0)
  have h0 (x) : A 0 x = B 0 x := by simp [A,Set.piecewise]
  have ha (t) : Measurable[F n] (A t) := (hB t).piecewise hu (hB 0)
  have hap (t x) : (A t x).PosDef := by
    by_cases h : x ∈ U <;> simp [A,h,hp]
  have ham (x) : Monotone (fun t => A t x) := by
    intro i j hij
    by_cases h : x ∈ U <;> simp [A,h,hmono x hij]
  have hau (t x) : A t x ≤ A 0 x + (L*(t:ℝ)) • (1:Mat d) := by
    rw [h0]
    by_cases h : x ∈ U
    · simpa [A,h] using h t
    · simp only [A,Set.piecewise,h,if_false]
      exact le_add_of_nonneg_right (Matrix.PosSemidef.one.smul
        (mul_nonneg (by linarith : 0 ≤ L) (Nat.cast_nonneg t))).nonneg
  obtain ⟨E,hE,pe,ee⟩ := hh μ F w hw hm hv n L hL A v ha hap ham hvm (fun x => by rw [h0];exact hl x) hau
  refine ⟨E,hE,pe,?_⟩
  intro x hx hg h t
  simpa [A,show x ∈ U from h] using ee x hx hg t
end TAC
namespace TAC
open Matrix GramCov.NoiseSquare Paper002.Moment.BurstWindow
-- main.tex 342–356. Choose perturbation constant before μ.
theorem restart_perturb12 (p q : ℕ) (θ : Vec (p+(q+1)))
    (σ ν : ℝ) (hν : 2 < ν) (k : ℕ) (c : ℕ → ℝ) (hc : Summable fun i => |c i|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : ClosedState p q)
    (hI : s.1.2.PosDef) (r w : ℕ → Ω → ℝ) (hr : ∀ i, Measurable (r i)) (hw : ∀ i, Measurable (w i)),
    ∀ (t : ℕ) (L δ : ℝ), 0 < L → 0 < δ →
    let f := fullReferenceFiltration r w hr hw
    let a := min (ν/2) 2
    let h := fun j ω => leverage
      (closedRun p q θ s (fun l => r l ω) (fun l => w l ω) (t+j)).1.2
      (closedTrajectory p q θ s (fun l => r l ω) (fun l => w l ω) (t+j))
    let e := fun j ω => closedResidual p q θ s (fun l => r l ω) (fun l => w l ω) (t+j)
    let d := fun j ω => perturb11 p q θ c (fun i => e i ω) j
    let run := fun ω => closedRun p q θ s (fun l => r l ω) (fun l => w l ω)
    let V := fun ω i => energy (run ω i).1.2 ((run ω i).1.1 - θ)
    (∀ i, μ[w i | f i] =ᵐ[μ] fun _ => 0) →
    2*δ^3*((1+C)*σ^2) ≤ 1/4 →
    ((p+(q+1)+1:ℕ) : ℝ≥0∞) * (ENNReal.ofReal (smallConstant 2) * ENNReal.ofReal (L^(1-(2:ℝ))/(2-1))) ≤
      ENNReal.ofReal ((δ^3/2)^(2:ℝ)/24) →
    (∀ i, positiveConditionalMoment (f i) μ (fun ω => ENNReal.ofReal (w i ω^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
    ENNReal.ofReal (smallConstant a) * ENNReal.ofReal (L^(1-a)/(a-1)) ≤
      ENNReal.ofReal ((δ^3/2)^a/24) →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | f t] ω ≤ 1/12) ∧
      ∀ ω ∉ E, ω ∈ levels μ r w hr hw ν k → (∀ i, closedGain p q (run ω i) ≠ 0) → ∀ n, (∀ j < n, h j ω ≤ 1) →
        ‖WithLp.toLp 2 (∑ j ∈ Finset.range n, w (t+j) ω • d j ω)‖ ≤
          δ^3*(L + (1+C)*σ^2*(∑ j ∈ Finset.range n, e j ω ^2)) ∧
        (∑ j ∈ Finset.range n, ‖WithLp.toLp 2 (d j ω)‖^2) ≤ C*(∑ j ∈ Finset.range n, e j ω ^2) ∧
        (∑ j ∈ Finset.range n, h j ω * w (t+j) ω^2) ≤
          δ^3*L + (σ^2+δ^3*(centeredMomentConstant (σ^2) a * (1+k))) *
          (2 * Real.log ((run ω (t+n)).1.2.det / (run ω t).1.2.det)) ∧
        V ω (t+n) + (∑ j ∈ Finset.range n, e j ω ^2)/4 ≤ V ω t +
          3*δ^3*L + (σ^2+δ^3*(centeredMomentConstant (σ^2) a * (1+k))) *
          (2 * Real.log ((closedRun p q θ s (fun l => r l ω) (fun l => w l ω) (t+n)).1.2.det /
            (closedRun p q θ s (fun l => r l ω) (fun l => w l ω) t).1.2.det)) := by

  obtain ⟨C,hC,hpert⟩ := perturb_energy p q θ c hc
  refine ⟨C,hC,?_⟩
  intro Ω m μ inst s hI r w hr hw t L δ hL hδ f a h e d run V hm hd h2 hv hs
  let b := fun j ω => e j ω / (1+h j ω)
  have hb (j) : Measurable[f (t+j)] (b j) := by
    have hp := closed_phi_adapted p q θ s r w hr hw (t+j)
    have hu := closed_run_adapted p q θ s r w hr hw (t+j)
    have her := closed_residual_adapted p q θ s r w hr hw (t+j)
    letI : MeasurableSpace Ω := f (t+j)
    have hh : Measurable (h j) := measurable_dot_product _ _ _ hp (measurable_matrix_mulVec _ _ _
      ((measurable_matrix_inverse _).comp hu.fst.snd) hp)
    exact her.div (measurable_const.add hh)
  obtain ⟨E,he,pe,ae⟩ := weighted_restart μ t p q θ s hI r w hr hw σ ν L δ hν hL hδ k hv hs
  obtain ⟨D,hdm,pd,ad⟩ := joint_mixed μ f t d b w
    (perturb_adapted f p q t θ c e (fun j => closed_residual_adapted p q θ s r w hr hw (t+j))) hb (full_reference_innovation_measurable r w hr hw)
    hm σ L δ hL hδ hv h2
  refine ⟨E ∪ D,he.union hdm,?_,?_⟩
  · have hi := (integrable_const (μ:=μ) (1:ℝ)).indicator he
    have hj := (integrable_const (μ:=μ) (1:ℝ)).indicator hdm
    have hle : (E ∪ D).indicator (fun _ => (1:ℝ)) ≤ᵐ[μ]
        E.indicator (fun _ => (1:ℝ)) + D.indicator (fun _ => (1:ℝ)) := by
      apply Eventually.of_forall
      intro ω
      by_cases hx : ω ∈ E <;> by_cases hy : ω ∈ D <;> simp [Set.indicator,hx,hy]
    filter_upwards [pe,pd,condExp_mono (m:=f t) ((integrable_const _).indicator (he.union hdm))
      (hi.add hj) hle,condExp_add hi hj (f t)] with ω hx hy hu hz
    rw [hz,Pi.add_apply] at hu
    linarith
  · intro ω hω hg hgain n hn
    have hx := ae ω (fun hx => hω (Or.inl hx)) hg n hn
    have hy := neg_le_abs _ |>.trans (ad ω (fun hy => hω (Or.inr hy)) n).1
    have hz : V ω (t+n) + (∑ j ∈ Finset.range n, e j ω ^2)/2 ≤
        V ω t + (∑ j ∈ Finset.range n, h j ω * w (t+j) ω^2) -
        2*(∑ j ∈ Finset.range n, w (t+j) ω*b j ω) :=
      lyapunov_prefix t p q θ s hI _ _ n hgain hn
    have hu : ∑ j ∈ Finset.range n, b j ω ^2 * σ^2 ≤
        (∑ j ∈ Finset.range n, e j ω ^2)*σ^2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hp : 0 ≤ h j ω := leverage_nonnegative _ _ (closed_information_positive p q θ s hI _ _ _)
      unfold b
      rw [div_pow]
      exact div_le_self (sq_nonneg _) (by nlinarith)
    have hr0 : 0 ≤ ∑ j ∈ Finset.range n, e j ω ^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hp := hpert (fun i => e i ω) n
    have hd' : ∑ j ∈ Finset.range n, ‖WithLp.toLp 2 (d j ω)‖ ^2 ≤ C*(∑ j ∈ Finset.range n, e j ω ^2) := hp
    have hu' : (∑ j ∈ Finset.range n, (b j ω ^2 + ‖WithLp.toLp 2 (d j ω)‖^2)*σ^2) ≤
        (1+C)*σ^2*(∑ j ∈ Finset.range n, e j ω ^2) := by
      simp_rw [add_mul,Finset.sum_add_distrib]
      rw [← Finset.sum_mul,← Finset.sum_mul]
      rw [← Finset.sum_mul] at hu
      linarith only [hu,mul_le_mul_of_nonneg_right hd' (sq_nonneg σ)]
    refine ⟨(ad ω (fun hy => hω (Or.inr hy)) n).2.trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu') (by positivity)),hd',hx,?_⟩
    linarith only [hx,hy,hz,mul_le_mul_of_nonneg_left hu' (show 0 ≤ δ^3 by positivity),
      mul_le_mul_of_nonneg_right hd hr0]
end TAC
namespace TAC
open Matrix Paper002.Moment.BurstWindow Finset GramCov.NoiseSquare
open scoped MatrixOrder
variable (p q : ℕ) (θ : Vec (p+(q+1)))
-- main.tex 358–376. Both actual score sequences, with their distinct time indices.
theorem two_scores12 (hg : θ (Fin.natAdd p 0) ≠ 0) (c : ℕ → ℝ)
    (hc : Summable fun j => |c j|) (hinv : (impulseInputPolynomial p q θ : PowerSeries ℝ)*PowerSeries.mk c=1)
    (σ ν δ : ℝ) (hs : 2<ν) (hd : 0 < δ) (hd1 : δ ≤ 1) (k : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : ClosedState p q) (hi : s.1.2.PosDef) (r w : ℕ → Ω → ℝ)
    (hr : ∀ i, Measurable (r i)) (hw : ∀ i, Measurable (w i)),
    let F := fullReferenceFiltration r w hr hw
    (∀ i, μ[w i | F i] =ᵐ[μ] fun _ => 0) →
    (∀ i, positiveConditionalMoment (F i) μ (fun x => ENNReal.ofReal (w i x^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
    ∀ n L : ℕ, H ≤ L →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ x ∂μ, 7/8 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F n] x) ∧
      ∀ x ∈ E, x ∈ levels μ r w hr hw ν k →
        let u := closedRun p q θ s (fun i => r i x) (fun i => w i x) n
        let y := fun i => r (n+i) x
        let f := fun i => w (n+i) x
        let A := comparison9 p q θ u y L
        (∀ t, A t ≤ A 0 + ((L:ℝ)/2*t) • (1:Mat (p+(q+1)))) →
        (∀ t, |∑ j ∈ range t, (f j^2-σ^2)| ≤ δ^2*((L:ℝ)+t)) →
        two11 p q θ u y f c L δ := by
  obtain ⟨K,hK,hb⟩ := physical_budget p q θ hg c hc hinv σ
  obtain ⟨H,hH,h1⟩ := local_score12.{u} (d:=p+(q+1)) σ ν K δ hs hK.le hd k
  obtain ⟨G,hG,h2⟩ := local_score12.{u} (d:=p+(q+1)) σ ν 1 δ hs zero_le_one hd k
  refine ⟨max H G,hH.trans (le_max_left _ _),?_⟩
  intro Ω m μ inst s hi r w hr hw F hm hv
  have hw' := full_reference_innovation_measurable r w hr hw
  intro n L hL
  let u := fun x => closedRun p q θ s (fun i => r i x) (fun i => w i x) n
  let y := fun x i => r (n+i) x
  let f := fun x i => w (n+i) x
  let A := fun t x => comparison9 p q θ (u x) (y x) L t
  let v := fun i x => clean11 p q θ (u x) c (y x) (f x) i
  let z := fun i x => ideal9 p q θ (u x) (y x) (i+1)
  have hu x : (u x).1.2.PosDef := closed_information_positive p q θ s hi _ _ n
  have ho x := row_order11 p q θ (u x) (hu x) (y x) L
  have hp (t x) : (A t x).PosDef := comparison_pos p q θ _ (hu x) _ _ _
  have hm' x : Monotone (fun i => A i x) := (ho x).1
  have hz := @known_rows p q θ Ω (F n) u (fun i => r (n+i))
    (closed_run_adapted p q θ s r w hr hw n) (fun i => full_reference_measurable r w hr hw _ n) L
  have hvm (i) : Measurable[F (n+i)] (v i) := by
    let e := fun j x => closedResidual p q θ s (fun l => r l x) (fun l => w l x) (n+j)
    have h := (closed_phi_adapted p q θ s r w hr hw (n+i)).sub
      (perturb_adapted F p q n θ c e (fun j => closed_residual_adapted p q θ s r w hr hw (n+j)) i)
    have heq (x) : closedResidual p q θ (u x) (y x) (f x) = fun j => e j x := by
      funext j
      simp only [u,y,f,closedResidual,closedTrajectory,run_tail,e]
    simpa only [v,clean11,heq,u,y,f,closedTrajectory,run_tail] using h
  obtain ⟨D,hD,pD,eD⟩ := h1 μ F w hw' hm hv n L (max_le_iff.mp hL).1 A v hz.2 hp hm' hvm (fun x => (ho x).2.1)
  obtain ⟨B,hB,pB,eB⟩ := h2 μ F w hw' hm hv n L (max_le_iff.mp hL).2 (fun t => A (t+1)) z
    (fun t => hz.2 _) (fun t => hp _) (fun x _ _ h => hm' x (Nat.succ_le_succ h))
    (fun j => (hz.1 (j+1)).mono (F.mono (Nat.le_add_right n j)) le_rfl)
    (fun x => (ho x).2.1.trans (hm' x (Nat.zero_le _)))
  refine ⟨Dᶜ ∩ Bᶜ,hD.compl.inter hB.compl,?_,?_⟩
  · have hh := GramCov.PredictableClock.conditional_intersection_lower (F n) μ (F.le _) Dᶜ Bᶜ hD.compl hB.compl
      (1/16) (1/16) (by
        filter_upwards [pD,conditional_complement (F n) μ (F.le _) D hD] with x hx hy
        rw [hy]; linarith) (by
        filter_upwards [pB,conditional_complement (F n) μ (F.le _) B hB] with x hx hy
        rw [hy]; linarith)
    norm_num at hh
    exact hh
  intro x hx hlevel st r' w' A' hup hsq t
  have hloc : x ∈ momentLocalization μ F w ν k := fun i => (hlevel i).2
  have hupper (i : ℕ) : A i x ≤ A 0 x + ((L:ℝ)*i) • (1:Mat (p+(q+1))) := by
    refine (hup i).trans (add_le_add le_rfl (smul_le_smul_of_nonneg_right ?_ Matrix.PosSemidef.one.nonneg))
    linarith [mul_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L) (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  have hshift (i : ℕ) : A (i+1) x ≤ A 1 x + ((L:ℝ)*i) • (1:Mat (p+(q+1))) := by
    cases i with
    | zero => simp
    | succ i =>
      refine (hup _).trans (add_le_add (hm' x (Nat.zero_le _))
        (smul_le_smul_of_nonneg_right ?_ Matrix.PosSemidef.one.nonneg))
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) i]
  have ht (i : ℕ) (a : Vec (p+(q+1))) (j : ℕ) (hj : j ≤ i)
      (ha : ‖WithLp.toLp 2 (inverseSqrt (A i x) *ᵥ a)‖ ≤ δ^2/4*Real.sqrt (clock9 L j)) :
      energy (A i x)⁻¹ a ≤ δ^4*clock9 L i/16 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) ha 2
    rw [inverse_sqrt_energy _ (hp i x),mul_pow,Real.sq_sqrt ((Nat.cast_nonneg L).trans ((clock_bounds L).2 j).1)] at h
    unfold energy
    linarith only [h,mul_le_mul_of_nonneg_left ((clock_bounds L).1 hj) (pow_nonneg hd.le 4)]
  constructor
  · exact ht t _ t le_rfl (eD x hx.1 hloc hupper t (fun j _ =>
      hb _ (hu x) _ _ L (j+1) δ hd.le hd1 (hsq _)))
  · rw [lag11]
    cases t with
    | zero => simp [energy,clock9]; positivity
    | succ i =>
      exact ht (i+1) _ i (Nat.le_succ _) (eB x hx.2 hloc hshift i (fun j _ => by
        rw [one_smul]; exact (ho x).2.2 (j+1)))
-- main.tex 315–376, 400–417, 521–530, 562. All events on the original space.
theorem joint_uniform12 (hp : 0 < p) (hg : θ (Fin.natAdd p 0) ≠ 0) (c : ℕ → ℝ)
    (hc : Summable fun j => |c j|) (hinv : (impulseInputPolynomial p q θ : PowerSeries ℝ)*PowerSeries.mk c=1)
    (hB : ∀z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    (σ ν : ℝ) (hs : 2<ν) (hσ : 0 < σ^2) (k : ℕ) :
    ∃ C K b R : ℝ, 0 ≤ C ∧ 1 ≤ K ∧ 0 < b ∧ 0 ≤ R ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 2*δ^3*((1+C)*σ^2) ≤ 1/4 →
    ∃ H : ℝ, 4 ≤ H ∧
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : ClosedState p q) (hi : s.1.2.PosDef) (r w : ℕ → Ω → ℝ)
    (hr : ∀ i, Measurable (r i)) (hw : ∀ i, Measurable (w i)),
    let F := fullReferenceFiltration r w hr hw
    (∀ i, μ[w i | F i] =ᵐ[μ] fun _ => 0) →
    (∀ i, positiveConditionalMoment (F i) μ (fun x => ENNReal.ofReal (w i x^2))
      =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) →
    ∀ n L : ℕ, H ≤ L →
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ x ∂μ, 1/2 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F n] x) ∧
      ∀ x ∈ E, x ∈ levels μ r w hr hw ν k →
        (∀ i, closedGain p q (closedRun p q θ s (fun j => r j x) (fun j => w j x) i) ≠ 0) →
        let u := closedRun p q θ s (fun i => r i x) (fun i => w i x) n
        let y := fun i => r (n+i) x
        let f := fun i => w (n+i) x
        K * (1 + coordinateSquare (closedTrajectory p q θ u y f 0)) ≤ L →
        mixed11 p q θ u y f c k L σ ν C δ ∧ two11 p q θ u y f c L δ ∧
        window_test p q θ u y f b R δ ∧
        (∀ t, |∑ j ∈ range t, (f j^2-σ^2)| ≤ δ^2*((L:ℝ)+t)) ∧
        ∃ v, optimal9 p q θ v ∧ Blocks.mass σ L ⌈Real.exp (L:ℝ)⌉₊ (test9 p q θ u y f L v) := by
  obtain ⟨C,hC,hmix⟩ := restart_perturb12.{u} p q θ σ ν hs k c hc
  obtain ⟨K,hK,hup⟩ := ideal_half11 p q θ hB k
  obtain ⟨b,R,hb,hR,ht⟩ := joint_test12.{u} p q θ hp ν σ k hs hσ
  refine ⟨C,K,b,R,hC,hK,hb,hR,?_⟩
  intro δ hd hd1 hsmall
  obtain ⟨J,hJ,hpair⟩ := two_scores12.{u} p q θ hg c hc hinv σ ν δ hs hd hd1 k
  obtain ⟨A,H,hA,_,hw0⟩ := ht δ hd hd1
  obtain ⟨P,_,hP⟩ := perturb_threshold (p+(q+1)+1) δ hd
  obtain ⟨Q,_,hQ⟩ := square_threshold (min (ν/2) 2) δ (lt_min (by linarith) (by norm_num)) hd
  let a := (1/4)/Real.log 2
  have ha : 0 < a := by unfold a; positivity
  refine ⟨max 4 (max J (max P (max Q (max A ((H+1/2+a*Real.log (1+2))/a))))),le_max_left _ _,?_⟩
  intro Ω m μ inst s hi r w hr hw F hm hv
  intro n L hL
  simp only [max_le_iff] at hL
  obtain ⟨hl,hj,hp',hq,ha',hl'⟩ := hL
  have hn := Real.add_one_le_exp (L:ℝ)
  have hN := Nat.le_ceil (Real.exp (L:ℝ))
  have hn' : 4 ≤ ⌈Real.exp (L:ℝ)⌉₊ := by exact_mod_cast (by linarith : (4:ℝ) ≤ ⌈Real.exp (L:ℝ)⌉₊)
  obtain ⟨B,hBm,pb,eb⟩ := hw0 μ r w hr hw s hm hv n _ L hn' ha'
    (by linarith [Nat.ceil_lt_add_one (Real.exp_pos (L:ℝ)).le])
    (by simpa only [mul_comm (L:ℝ) a] using (div_le_iff₀ ha).mp hl')
  obtain ⟨D,hD,pD,eD⟩ := hmix μ s hi r w hr hw n L δ (by linarith) hd hm hsmall (hP _ hp') hv (hQ _ hq)
  obtain ⟨S,hS,pS,eS⟩ := hpair μ s hi r w hr hw hm hv n L hj
  refine ⟨B ∩ (Dᶜ ∩ S),hBm.inter (hD.compl.inter hS),?_,?_⟩
  · have pp := GramCov.PredictableClock.conditional_intersection_lower (F n) μ (F.le _) Dᶜ S hD.compl hS
      (1/12) (1/8) (by
        filter_upwards [pD,conditional_complement (F n) μ (F.le _) D hD] with x hx hy
        rw [hy]; linarith) (by norm_num; exact pS)
    have hh := GramCov.PredictableClock.conditional_intersection_lower (F n) μ (F.le _) B (Dᶜ ∩ S)
      hBm (hD.compl.inter hS) (7/24) (1/12+1/8) (by norm_num; exact pb) pp
    norm_num at hh
    exact hh
  intro x hx hlevel hgain u y f hentry
  obtain ⟨hw',hsq,hW⟩ := eb x hx.1 hlevel
  have hu : u.1.2.PosDef := closed_information_positive p q θ s hi _ _ n
  refine ⟨?_,eS x hx.2.2 hlevel (hup u hu y f (fun j => (hlevel _).1) L hentry) hsq,hw',hsq,hW⟩
  have he := eD x hx.2.1 hlevel hgain
  have her : closedResidual p q θ u y f = fun j => closedResidual p q θ s
      (fun i => r i x) (fun i => w i x) (n+j) := by
    funext j
    simp only [u,y,f,closedResidual,closedTrajectory,run_tail]
  intro t h
  simpa only [her,u,y,f,closedTrajectory,run_tail,Nat.add_zero] using
    he t (by simpa only [u,y,f,closedTrajectory,run_tail] using h)
end TAC
namespace TAC
open Matrix Finset Asymptotics Paper002.Moment.BurstWindow
-- Lemma 2, main.tex 196–206, 562–577. The constant is independent of
-- the initial state, noise law, reference sequence and restart time.
theorem arx_uniform12 (p q : ℕ) (θ : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hp : 0 < p) (k : ℕ) (Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ Δ^2/16 ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Paper002.ClosedState p q) (hi : s.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (hm : ∀j,μ[w j|Paper002.fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (hv : ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hlev : ∀ᵐ ω ∂μ, ω ∈ levels μ r w hr hw ν k)
    (hd : ∀ᵐ ω ∂μ, ∀ j, closedGain p q
      (closedRun p q θ s (fun l => r l ω) (fun l => w l ω) j) ≠ 0),
    let run := fun n ω => closedRun p q θ s (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory p q θ s (fun j => r j ω) (fun j => w j ω)
    let V := fun ω n => energy (run n ω).1.2 ((run n ω).1.1-θ)
    let M := fun ω => information s.1.2 (v ω)
    let L := fun ω n => smallestEigenvalue (by omega) (M ω n)
      (information_positive_all _ (v ω) hi n).isHermitian
    let D := fun ω n => Real.log (1+‖GramCov.euclideanOperator (M ω n)‖ / L ω n)
    let ε := fun ω => closedResidual p q θ s (fun j => r j ω) (fun j => w j ω)
    let F := fullReferenceFiltration r w hr hw
    let err := fun n ω => ‖WithLp.toLp 2 ((run n ω).1.1-θ)‖
    ∀ n : ℕ, ∀ᵐ ω ∂μ,
      1+V ω n+GuoBursts.physicalHistorySquare p q (run n ω)+D ω n ≤ a₀*L ω n →
      1/2 ≤ μ[({x | (∃ z : ℚ, (z:ℝ) < Δ ∧ ∀ i ≥ n, err i x ≤ z) ∧
        (fun t => ∑ j ∈ range t, ε x j^2) =O[atTop] (fun t => Real.log (t:ℝ))}.indicator
        (fun _ => (1:ℝ))) | F n] ω := by
  have hb : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0 := by
    intro z hz
    simpa only [Polynomial.eval_map,Polynomial.aeval_def,GramCov.GrowthState.trueInputCoefficients,
      input_polynomial_ofFn] using hB z hz
  have hg : θ (Fin.natAdd p 0) ≠ 0 := by
    have h0 := hb 0 (by simp)
    simpa [impulseInputPolynomial,Fin.sum_univ_succ] using h0
  -- Lemmas 4–6. All constants are chosen before the time and the stratum.
  obtain ⟨c,_,hc,_,hinv⟩ := GramCov.SourceWeak.minimum_phase_causal_inverse _ hb
  obtain ⟨C,K,b,R,hC,hK,hb',hR,hevent⟩ := joint_uniform12.{u} p q θ hp hg c hc hinv hB σ ν hν hσ k
  obtain ⟨α,U,hα,hU,hen⟩ := energy11 p q θ hB k k σ ν C hC
  obtain ⟨β,W,hβ,hW,hsum⟩ := sum11 p q hp θ hg hB c hc hinv k σ U hσ
  let Z := max (4*U) W
  have hz : 1 ≤ Z := hW.trans (le_max_right _ _)
  obtain ⟨H,J,Q,hH,hJ,hQ,hstop⟩ := stopped11 p q θ hB k b R Z hb' hR hz
  obtain ⟨P,hP,hout⟩ := physical_nonexit p q θ hg hb J hJ
  obtain ⟨δ,hδ,hd1,ha,hb2,hg2,hsmall,h1,h2,h3,h4⟩ :=
    radius11 (min α Δ) β _ H P C σ (lt_min hα hΔ) hβ (abs_pos.mpr hg) hH hP hC
  obtain ⟨T,hT,he⟩ := hevent δ hδ hd1 h4
  obtain ⟨a,ha',hs⟩ := stratum11 T K Q δ σ hT hK hQ hδ
  have hda := ha.trans (min_le_left _ _)
  have hdd := ha.trans (min_le_right _ _)
  obtain ⟨a₀,ha₀,hΔ₀,hentry₀⟩ := history_entry12 p q θ hg k a Δ ha' hΔ
  refine ⟨a₀,ha₀,hΔ₀,?_⟩
  intro Ω mΩ μ inst s hi r w hr hw hm hv hlev hd
  intro run v V M L D ε F err
  intro n
  let I := {ω | 1+V ω n+coordinateSquare (v ω n)+D ω n ≤ a*L ω n}
  have hI : MeasurableSet[F n] I := entry11 p q θ μ s hi r w hr hw n a
  have hpos ω : (run n ω).1.2.PosDef := closed_information_positive p q θ s hi _ _ n
  have hM ω : (run n ω).1.2 = M ω n := closed_information p q θ s _ _ n
  have hM' : Measurable[F n] (fun ω => M ω n) := by
    simp only [M,v,← closed_information]
    exact (closed_run_adapted p q θ s r w hr hw n).fst.snd
  have hL : Measurable[F n] (fun ω => L ω n) :=
    GramCov.FirCooling.smallest_eigenvalue_measurable (mΩ := F n) (by omega) _ hM'
      (fun ω => (information_positive_all _ (v ω) hi n).isHermitian)
  have hLp (ω) : 0 < L ω n := GramCov.FirCooling.smallest_eigenvalue_positive
    (by omega) _ _ (information_positive_all _ (v ω) hi n)
  let G := fun j : ℕ => I ∩ {ω | (j:ℝ) ≤ L ω n ∧ L ω n < (j:ℝ)+1}
  let S := {x | (∃ z : ℚ, (z:ℝ) < Δ ∧ ∀ i ≥ n, err i x ≤ z) ∧
        (fun t => ∑ j ∈ range t, ε x j^2) =O[atTop] (fun t => Real.log (t:ℝ))}
  have goal (j : ℕ) : ∀ᵐ ω ∂μ, ω ∈ G j →
      1/2 ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] ω := by
    have hG : MeasurableSet[F n] (G j) := hI.inter
      ((measurableSet_le measurable_const hL).inter (measurableSet_lt hL measurable_const))
    have hentry (ω) (hω : ω ∈ I) (hl : (j:ℝ) ≤ L ω n) (hu : L ω n < (j:ℝ)+1) :=
      hs j (L ω n) (V ω n) (coordinateSquare (v ω n)) ‖GramCov.euclideanOperator (M ω n)‖
        (GramCov.FirCooling.smallest_eigenvalue_positive (by omega) _ _ (information_positive_all _ (v ω) hi n))
        hl hu (by simpa [energy,V] using (hpos ω).posSemidef.2 ((run n ω).1.1-θ))
        (sum_nonneg fun _ _ => sq_nonneg _) (norm_nonneg _) hω
    by_cases hj : T ≤ (j:ℝ)
    · obtain ⟨E,hE,pE,eE⟩ := he μ s hi r w hr hw hm hv n j hj
      refine local_joint12 μ p q θ hB s hi r w hr hw σ ν hσ hν hm hv
        (hlev.mono fun _ hl => ⟨k,Nat.cast_nonneg _,fun i => (hl i).2⟩)
        (hlev.mono fun _ hl => ⟨k,fun i => (hl i).1⟩) hd n (G j ∩ E)
        ((F.le _ _ hG).inter hE) (fun _ => 1/2) (fun x => x ∈ G j) Δ (δ/2)
        (by linarith) (restrict11 μ F n _ _ hG hE pE) ?_
      filter_upwards [hd,hlev] with ω hgain hlevel
      rintro ⟨⟨hω,hl,hu⟩,hωE⟩
      obtain ⟨_,hV,hK0,hQ0,hs0,hM0⟩ := hentry ω hω hl hu
      let y := fun i => r (n+i) ω
      let f := fun i => w (n+i) ω
      have hphi : closedTrajectory p q θ (run n ω) y f 0 = v ω n := rfl
      have hy (i) : |y i| ≤ (k:ℝ) := (hlevel _).1
      have hd' (i) : closedGain p q (closedRun p q θ (run n ω) y f i) ≠ 0 := by
        unfold run y f
        rw [run_tail]
        exact hgain _
      have hlo (x) : (j:ℝ)*coordinateSquare x ≤ energy (run n ω).1.2 x := by
        rw [hM]
        exact (mul_le_mul_of_nonneg_right hl (sum_nonneg fun _ _ => sq_nonneg _)).trans
          (GramCov.FirCooling.smallest_eigenvalue_quadratic_bound (by omega) _ (information_positive_all _ (v ω) hi n).isHermitian x)
      have h0 : coordinateSquare (v ω n) ≤ j := by
        have hx : 0 ≤ coordinateSquare (v ω n) := sum_nonneg fun _ _ => sq_nonneg _
        linarith [le_mul_of_one_le_left (show 0 ≤ 1+coordinateSquare (v ω n) by linarith) hK]
      have hj' : 1 ≤ j := by exact_mod_cast (by linarith : (1:ℝ) ≤ j)
      obtain ⟨hmix,htwo,hwin,hsq,hmass⟩ := eE ω hωE hlevel hgain hK0
      have en := hen (run n ω) (hpos ω) y f c hy j hj' hlo h0 δ hδ.le hd1 hda hV hsq hd' hmix htwo
      have su := hsum (run n ω) (hpos ω) y f hy j hj' δ hδ.le hd1 hb2 h0
        (by rw [hM]; exact hM0) hsq hmass htwo en
      have we := weighted11 p q θ (run n ω) (hpos ω) y f c j δ U hd1 en
      obtain ⟨hl',hv',hm'',hp',hpos',hgram,hscore,hnoise⟩ :=
        hstop (run n ω) y f j δ σ (hpos ω) hj' hδ.le hd1 hg2 hsmall hy hd' hlo hQ0 hs0 hwin
          (fun t ht => (we t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            ((Nat.cast_nonneg j).trans ((clock_bounds j).2 t).1)))
          (fun t ht => (su t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))))
          (fun t ht => (en t ht).2.2.2.1) hsq
      have ho := hout (run n ω) y f (hpos ω) hd' δ σ j (clock9 j) _ hδ hl' hv' hm'' hp' h1 h2 h3
        hpos' hgram hscore hnoise
      refine ⟨?_,δ,?_⟩
      · intro i hi'
        let t := i-n
        let x := (closedRun p q θ (run n ω) y f t).1.1 - θ
        have hx := (hgram t (fun j _ => ho j) x).2.1.trans_lt (ho t).2
        rw [coordinate_square_euclidean] at hx
        have hxx : ‖WithLp.toLp 2 x‖ ≤ δ/2 := by
          have hsq' : ‖WithLp.toLp 2 x‖^2 < (δ/2)^2 := by
            apply lt_of_mul_lt_mul_left _ (hp' t).le
            linarith only [hx]
          nlinarith
        simpa only [x,t,run,y,f,run_tail,Nat.add_sub_of_le hi'] using hxx
      filter_upwards [eventually_ge_atTop n] with i hi'
      have hh' := (ho (i-n)).1.le
      simp only [run,y,f,closedTrajectory,run_tail,Nat.add_sub_of_le hi'] at hh'
      exact hh'
    · filter_upwards with ω
      rintro ⟨hω,hl,hu⟩
      exact False.elim (hj (hentry ω hω hl hu).1)
  filter_upwards [ae_all_iff.mpr goal,hlev] with ω hh hl
  intro h
  apply hh ⌊L ω n⌋₊
  refine ⟨?_,Nat.floor_le (hLp ω).le,Nat.lt_floor_add_one _⟩
  refine hentry₀ (run n ω) (r n ω) (L ω n) (D ω n) (hl n).1 (hLp ω)
    (log_nonneg (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (hLp ω).le))) ?_ h
  rw [hM]
  intro x
  simpa [coordinateSquare,dotProduct,sq] using
    GramCov.FirCooling.smallest_eigenvalue_quadratic_bound (by omega) _
      (information_positive_all _ (v ω) hi n).isHermitian x
end TAC
