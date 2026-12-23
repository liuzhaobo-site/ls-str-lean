import LegacyPaper002.ClosedLoop
import LegacyPaper002.FailureLimit
import Mathlib.Probability.Martingale.Convergence

set_option autoImplicit false

namespace Paper002

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ProbabilityTheory Topology

theorem conditional_indicator_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (E : Set Ω)
    (hE : MeasurableSet[⨆ n, F n] E) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[E.indicator (fun _ => (1 : ℝ)) | F n]) ω)
      atTop (𝓝 (E.indicator (fun _ => (1 : ℝ)) ω)) := by
  have hle : (⨆ n, F n) ≤ mΩ := iSup_le fun n => F.le n
  have hint : Integrable (E.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator (hle _ hE)
  exact hint.tendsto_ae_condExp (stronglyMeasurable_const.indicator hE)

theorem conditional_failure_null {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (E : Set Ω)
    (hE : MeasurableSet[⨆ n, F n] E)
    (hlocal : ∀ᵐ ω ∂μ, ω ∈ E → ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ k in atTop, (μ[E.indicator (fun _ => (1 : ℝ)) | F (τ k)]) ω ≤ 1 / 2 + e k) :
    μ E = 0 := by
  have hnot : ∀ᵐ ω ∂μ, ω ∉ E := by
    filter_upwards [conditional_indicator_limit μ F E hE, hlocal] with ω hlim hω
    intro hmem
    obtain ⟨τ, ht, e, he, hb⟩ := hω hmem
    have h1 : Tendsto (fun n => (μ[E.indicator (fun _ => (1 : ℝ)) | F n]) ω)
        atTop (𝓝 1) := by simpa only [Set.indicator_of_mem hmem] using hlim
    exact failure_probability_contradiction _ e τ h1 he ht hb
  simpa only [ae_iff, not_not] using hnot

theorem localized_failure_null {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Countable I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (failure : Set Ω)
    (D : I → Set Ω) (hf : MeasurableSet[⨆ n, F n] failure)
    (hD : ∀ i, MeasurableSet[⨆ n, F n] (D i))
    (hcover : ∀ᵐ ω ∂μ, ∃ i, ω ∈ D i)
    (hlocal : ∀ i, ∀ᵐ ω ∂μ, ω ∈ failure ∩ D i →
      ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ k in atTop,
          (μ[(failure ∩ D i).indicator (fun _ => (1 : ℝ)) | F (τ k)]) ω ≤ 1 / 2 + e k) :
    μ failure = 0 := by
  have hz (i : I) : μ (failure ∩ D i) = 0 :=
    conditional_failure_null μ F _ (hf.inter (hD i)) (hlocal i)
  have hall : ∀ᵐ ω ∂μ, ∀ i, ω ∉ failure ∩ D i := by
    apply ae_all_iff.mpr
    intro i
    simpa only [ae_iff, not_not] using hz i
  have hnot : ∀ᵐ ω ∂μ, ω ∉ failure := by
    filter_upwards [hall, hcover] with ω hω hc
    obtain ⟨i, hi⟩ := hc
    exact fun hfω => hω i ⟨hfω, hi⟩
  simpa only [ae_iff, not_not] using hnot

theorem bigO_nat_countable (f : ℕ → ℝ) :
    f =O[atTop] (fun n => (n : ℝ)) ↔ ∃ K : ℕ, ∃ N : ℕ,
      ∀ n, N ≤ n → ‖f n‖ ≤ (K : ℝ) * ‖(n : ℝ)‖ := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := isBigO_iff.mp h
    obtain ⟨K, hK⟩ := exists_nat_ge C
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    exact ⟨K, N, fun n hn => (hN n hn).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))⟩
  · rintro ⟨K, N, h⟩
    exact isBigO_iff.mpr ⟨K, eventually_atTop.mpr ⟨N, h⟩⟩

theorem measurable_bigO_nat {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℝ) (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {ω | (fun n => f n ω) =O[atTop] (fun n => (n : ℝ))} := by
  have hset : MeasurableSet {ω | ∃ K : ℕ, ∃ N : ℕ,
      ∀ n, N ≤ n → ‖f n ω‖ ≤ (K : ℝ) * ‖(n : ℝ)‖} := by
    simp only [Set.setOf_exists, Set.setOf_forall]
    exact MeasurableSet.iUnion fun K => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        measurableSet_le (hf n).norm measurable_const
  convert hset using 1
  ext ω
  exact bigO_nat_countable _

theorem measurable_littleO_nat {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℝ) (hf : ∀ n, Measurable (f n)) (hzero : ∀ ω, f 0 ω = 0) :
    MeasurableSet {ω | (fun n => f n ω) =o[atTop] (fun n => (n : ℝ))} := by
  have hset := measurableSet_tendsto (l := atTop) (𝓝 (0 : ℝ))
    (fun n => (hf n).div_const (n : ℝ))
  convert hset using 1
  ext ω
  apply isLittleO_iff_tendsto
  intro n hn
  have : n = 0 := by exact_mod_cast hn
  simpa only [this] using hzero ω

noncomputable def closedFailure {Ω : Type*} (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → Ω → ℝ) : Set Ω :=
  {x | ¬ ((fun n => regressorEnergy
      (closedTrajectory p q truth s₀ (fun j => r j x) (fun j => w j x)) n) =O[atTop]
        (fun n => (n : ℝ)) ∧
    (fun n => ∑ j ∈ Finset.range n,
      closedResidual p q truth s₀ (fun k => r k x) (fun k => w k x) j ^ 2) =o[atTop]
        (fun n => (n : ℝ)))}

theorem closed_failure_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → Ω → ℝ)
    (hr : ∀ n, Measurable (r n)) (hw : ∀ n, Measurable (w n)) :
    MeasurableSet[⨆ n, fullReferenceFiltration r w hr hw n] (closedFailure p q truth s₀ r w) := by
  let m := ⨆ n, fullReferenceFiltration r w hr hw n
  have hφ (n : ℕ) : Measurable[m] (fun x =>
      closedTrajectory p q truth s₀ (fun j => r j x) (fun j => w j x) n) :=
    (@closed_phi_adapted Ω mΩ p q truth s₀ r w hr hw n).mono (le_iSup _ n) le_rfl
  have hε (n : ℕ) : Measurable[m] (fun x =>
      closedResidual p q truth s₀ (fun j => r j x) (fun j => w j x) n) :=
    (@closed_residual_adapted Ω mΩ p q truth s₀ r w hr hw n).mono (le_iSup _ n) le_rfl
  have hrn (n : ℕ) : Measurable[m] (fun x => regressorEnergy
      (closedTrajectory p q truth s₀ (fun j => r j x) (fun j => w j x)) n) := by
    apply measurable_const.add
    apply Finset.measurable_sum
    intro j _
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp (hφ j)).pow_const 2)
  have hRn (n : ℕ) : Measurable[m] (fun x => ∑ j ∈ Finset.range n,
      closedResidual p q truth s₀ (fun k => r k x) (fun k => w k x) j ^ 2) :=
    Finset.measurable_sum _ fun j _ => (hε j).pow_const 2
  exact ((@measurable_bigO_nat Ω m _ hrn).inter
    (@measurable_littleO_nat Ω m _ hRn (fun _ => by simp))).compl


theorem closed_performance_of_conditional_success {Ω I : Type*}
    [mΩ : MeasurableSpace Ω] [Countable I] (μ : Measure Ω) [IsFiniteMeasure μ]
    (p q : ℕ) (truth : Vec (p + (q + 1))) (s₀ : ClosedState p q)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n, Measurable (r n)) (hw : ∀ n, Measurable (w n))
    (D : I → Set Ω) (hD : ∀ i, MeasurableSet[⨆ n, fullReferenceFiltration r w hr hw n] (D i))
    (hcover : ∀ᵐ ω ∂μ, ∃ i, ω ∈ D i)
    (hlocal : ∀ i, ∀ᵐ ω ∂μ, ω ∈ closedFailure p q truth s₀ r w ∩ D i →
      ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ k in atTop,
          (μ[(closedFailure p q truth s₀ r w ∩ D i).indicator (fun _ => (1 : ℝ)) |
            fullReferenceFiltration r w hr hw (τ k)]) ω ≤ 1 / 2 + e k) :
    ∀ᵐ ω ∂μ,
      (fun n => regressorEnergy
        (closedTrajectory p q truth s₀ (fun j => r j ω) (fun j => w j ω)) n) =O[atTop]
          (fun n => (n : ℝ)) ∧
      (fun n => ∑ j ∈ Finset.range n,
        closedResidual p q truth s₀ (fun j => r j ω) (fun j => w j ω) j ^ 2) =o[atTop]
          (fun n => (n : ℝ)) := by
  have hz := localized_failure_null μ (fullReferenceFiltration r w hr hw) _ D
    (closed_failure_measurable p q truth s₀ r w hr hw) hD hcover hlocal
  have hnot : ∀ᵐ ω ∂μ, ω ∉ closedFailure p q truth s₀ r w := by
    simpa only [ae_iff, not_not] using hz
  filter_upwards [hnot] with ω hω
  simpa only [closedFailure, Set.mem_setOf_eq, not_not] using hω


theorem lower_power_bound (z s ν : ℝ) (hs : 0 ≤ s) (hsν : s ≤ ν) :
    |z| ^ s ≤ 1 + |z| ^ ν := by
  by_cases hz : |z| ≤ 1
  · exact (Real.rpow_le_one (abs_nonneg _) hz hs).trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hz) hsν).trans (le_add_of_nonneg_left zero_le_one)

theorem lower_conditional_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r w : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j))
    (s ν : ℝ) (hs : 0 ≤ s) (hsν : s ≤ ν) :
    ∀ᵐ ω ∂μ, ∀ n,
      positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
        (fun x => ENNReal.ofReal (|w n x| ^ s)) ω ≤
      1 + positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
        (fun x => ENNReal.ofReal (|w n x| ^ ν)) ω := by
  apply ae_all_iff.mpr
  intro n
  have hψ (α : ℝ) : Measurable (fun z : ℝ => ENNReal.ofReal (|z| ^ α)) :=
    (continuous_abs.measurable.pow_const α).ennreal_ofReal
  filter_upwards [source_positive_moment_law μ r w hr hw n _ (hψ s),
    source_positive_moment_law μ r w hr hw n _ (hψ ν)] with ω hS hN
  rw [hS, hN]
  calc
    _ ≤ ∫⁻ z, (1 + ENNReal.ofReal (|z| ^ ν))
        ∂fullNoiseLaw (μ.map (referenceNoisePath r w)) n (referenceNoisePath r w ω) := by
      apply lintegral_mono
      intro z
      calc
        _ ≤ ENNReal.ofReal (1 + |z| ^ ν) := ENNReal.ofReal_le_ofReal (lower_power_bound z s ν hs hsν)
        _ = _ := by rw [ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (abs_nonneg _) _), ENNReal.ofReal_one]
    _ = _ := by rw [lintegral_add_left measurable_const]; simp [fullNoiseLaw]

theorem lower_moment_uniform_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r w : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j))
    (s ν : ℝ) (hs : 0 ≤ s) (hsν : s ≤ ν)
    (hν : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
        (fun x => ENNReal.ofReal (|w n x| ^ ν)) ω ≤ ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
        (fun x => ENNReal.ofReal (|w n x| ^ s)) ω ≤ ENNReal.ofReal K := by
  filter_upwards [lower_conditional_moment μ r w hr hw s ν hs hsν, hν] with ω hω hK
  obtain ⟨K, hK0, hK⟩ := hK
  refine ⟨1 + K, by linarith, fun n => ?_⟩
  calc
    _ ≤ 1 + ENNReal.ofReal K := (hω n).trans (add_le_add_left (hK n) 1)
    _ = _ := by rw [ENNReal.ofReal_add zero_le_one hK0, ENNReal.ofReal_one]

noncomputable def momentLocalization {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (s : ℝ) (m : ℕ) : Set Ω :=
  {ω | ∀ n, positiveConditionalMoment (F n) μ
    (fun x => ENNReal.ofReal (|w n x| ^ s)) ω ≤ ENNReal.ofReal (m : ℝ)}

theorem moment_localization_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (s : ℝ) (m : ℕ) : MeasurableSet[⨆ n, F n] (momentLocalization μ F w s m) := by
  simp only [momentLocalization, Set.setOf_forall]
  apply MeasurableSet.iInter
  intro n
  have hm := (@positive_moment_measurable Ω (F n) mΩ μ _
    (fun x => ENNReal.ofReal (|w n x| ^ s))).mono (le_iSup (fun n => F n) n) le_rfl
  exact measurableSet_le hm measurable_const

theorem moment_localization_cover {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ) (s : ℝ)
    (hs : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x| ^ s)) ω ≤ ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ, ∃ m : ℕ, ω ∈ momentLocalization μ F w s m := by
  filter_upwards [hs] with ω hω
  obtain ⟨K, _, hK⟩ := hω
  obtain ⟨m, hm⟩ := exists_nat_ge K
  exact ⟨m, fun n => (hK n).trans (ENNReal.ofReal_le_ofReal hm)⟩


theorem admissible_moment_order (ν : ℝ) (hν : 2 < ν) :
    ∃ s : ℝ, 2 < s ∧ s < ν ∧ s < 3 := by
  obtain ⟨s, hs, htop⟩ := exists_between (lt_min hν (by norm_num : (2 : ℝ) < 3))
  exact ⟨s, hs, (lt_min_iff.mp htop).1, (lt_min_iff.mp htop).2⟩

noncomputable def jointLocalization {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (r w : ℕ → Ω → ℝ)
    (s : ℝ) (i : ℕ × ℕ) : Set Ω :=
  {ω | ∀ j, |r j ω| ≤ (i.1 : ℝ)} ∩ momentLocalization μ F w s i.2

theorem joint_localization_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r w : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j)) (s : ℝ) (i : ℕ × ℕ) :
    MeasurableSet[⨆ n, fullReferenceFiltration r w hr hw n]
      (jointLocalization μ (fullReferenceFiltration r w hr hw) r w s i) := by
  let F := fullReferenceFiltration r w hr hw
  have hreference : MeasurableSet[⨆ n, F n]
      {ω | ∀ j, |r j ω| ≤ (i.1 : ℝ)} := by
    letI : MeasurableSpace Ω := ⨆ n, F n
    simp only [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro j
    have hj : Measurable (r j) :=
      (@full_reference_measurable Ω mΩ r w hr hw j 0).mono
        (le_iSup (fun n => F n) 0) le_rfl
    exact measurableSet_le hj.norm measurable_const
  exact hreference.inter (@moment_localization_measurable Ω mΩ μ _ F w s i.2)

theorem joint_localization_cover {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r w : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j))
    (s ν : ℝ) (hs : 0 ≤ s) (hsν : s ≤ ν)
    (hreference : ∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ j, |r j ω| ≤ K)
    (hν : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
        (fun x => ENNReal.ofReal (|w n x| ^ ν)) ω ≤ ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ, ∃ i : ℕ × ℕ,
      ω ∈ jointLocalization μ (fullReferenceFiltration r w hr hw) r w s i := by
  have hmoment := moment_localization_cover μ (fullReferenceFiltration r w hr hw) w s
    (lower_moment_uniform_bound μ r w hr hw s ν hs hsν hν)
  filter_upwards [hreference, hmoment] with ω hrω hmω
  obtain ⟨K, hK⟩ := hrω
  obtain ⟨l, hl⟩ := exists_nat_ge K
  obtain ⟨m, hm⟩ := hmω
  exact ⟨(l, m), (fun j => (hK j).trans hl), hm⟩

end Paper002
