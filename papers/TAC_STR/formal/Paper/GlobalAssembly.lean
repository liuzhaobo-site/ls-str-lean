import Paper.ReferenceFiltration
import Mathlib.Probability.Martingale.Convergence

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ProbabilityTheory Topology BigOperators

-- Reuse the verified paper_002 limit/Lévy mechanism; the source bound here is3/4.
theorem recovery_probability_contradiction (probability remainder : ℕ → ℝ) (times : ℕ → ℕ)
    (c : ℝ) (hc : c < 1) (hprobability : Tendsto probability atTop (𝓝 1))
    (hremainder : Tendsto remainder atTop (𝓝 0)) (htimes : Tendsto times atTop atTop)
    (hbound : ∀ᶠ n in atTop, probability (times n) ≤ c+remainder n) : False := by
  have hleft := hprobability.comp htimes
  have hright := (tendsto_const_nhds (x := c)).add hremainder
  have hle := le_of_tendsto_of_tendsto hleft hright hbound
  have hh : (1:ℝ)≤c := by simpa using hle
  exact not_le_of_gt hc hh

theorem conditional_indicator_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) (E : Set Ω)
    (hE : MeasurableSet[⨆ n, ℱ n] E) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[E.indicator (fun _ => (1:ℝ)) | ℱ n] ω)
      atTop (𝓝 (E.indicator (fun _ => (1:ℝ)) ω)) := by
  have hle : (⨆ n, ℱ n)≤mΩ := iSup_le fun n => ℱ.le n
  have hint : Integrable (E.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const 1).indicator (hle _ hE)
  exact hint.tendsto_ae_condExp (stronglyMeasurable_const.indicator hE)

theorem conditional_recovery_null {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) (E : Set Ω)
    (hE : MeasurableSet[⨆ n, ℱ n] E) (c : ℝ) (hc : c < 1)
    (hlocal : ∀ᵐ ω ∂μ, ω ∈ E → ∃ times : ℕ → ℕ, Tendsto times atTop atTop ∧
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ k in atTop, μ[E.indicator (fun _ => (1:ℝ)) | ℱ (times k)] ω ≤ c+e k) :
    μ E=0 := by
  have hnot : ∀ᵐ ω ∂μ, ω ∉ E := by
    filter_upwards [conditional_indicator_limit μ ℱ E hE,hlocal] with ω hlim hω
    intro hmem
    obtain ⟨times,ht,e,he,hb⟩ := hω hmem
    have h1 : Tendsto (fun n => μ[E.indicator (fun _ => (1:ℝ)) | ℱ n] ω) atTop (𝓝 1) := by
      simpa only [Set.indicator_of_mem hmem] using hlim
    exact recovery_probability_contradiction _ e times c hc h1 he ht hb
  simpa only [ae_iff,not_not] using hnot

theorem localized_recovery_null {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Countable I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) (failure : Set Ω)
    (D : I → Set Ω) (hf : MeasurableSet[⨆ n, ℱ n] failure)
    (hD : ∀ i, MeasurableSet[⨆ n, ℱ n] (D i)) (hcover : ∀ᵐ ω ∂μ, ∃ i, ω ∈ D i)
    (c : ℝ) (hc : c < 1)
    (hlocal : ∀ i, ∀ᵐ ω ∂μ, ω ∈ failure ∩ D i →
      ∃ times : ℕ → ℕ, Tendsto times atTop atTop ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ k in atTop, μ[(failure ∩ D i).indicator (fun _ => (1:ℝ)) | ℱ (times k)] ω ≤ c+e k) :
    μ failure=0 := by
  have hz (i : I) : μ (failure ∩ D i)=0 :=
    conditional_recovery_null μ ℱ _ (hf.inter (hD i)) c hc (hlocal i)
  have hall : ∀ᵐ ω ∂μ, ∀ i, ω ∉ failure ∩ D i := by
    apply ae_all_iff.mpr
    intro i
    simpa only [ae_iff,not_not] using hz i
  have hnot : ∀ᵐ ω ∂μ, ω ∉ failure := by
    filter_upwards [hall,hcover] with ω hω hC
    obtain ⟨i,hi⟩ := hC
    exact fun hfω => hω i ⟨hfω,hi⟩
  simpa only [ae_iff,not_not] using hnot

theorem measurable_littleO_nat {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℝ) (hf : ∀ n, Measurable (f n)) (hzero : ∀ ω, f 0 ω=0) :
    MeasurableSet {ω | (fun n => f n ω) =o[atTop] (fun n => (n:ℝ))} := by
  have hset := measurableSet_tendsto (l := atTop) (𝓝 (0:ℝ)) (fun n => (hf n).div_const (n:ℝ))
  convert hset using 1
  ext ω
  apply isLittleO_iff_tendsto
  intro n hn
  have : n=0 := by exact_mod_cast hn
  simpa only [this] using hzero ω

noncomputable def closedTrackingFailure {Ω : Type*} (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (r w : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ¬ (fun n => ∑ j ∈ Finset.range n,
    closedResidual p q truth s₀ (fun k => r k ω) (fun k => w k ω) j^2) =o[atTop] (fun n => (n:ℝ))}

theorem closed_tracking_failure_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q) (r w : ℕ → Ω → ℝ)
    (hr : ∀ n, Measurable (r n)) (hw : ∀ n, Measurable (w n)) :
    MeasurableSet[⨆ n, fullReferenceFiltration r w hr hw n] (closedTrackingFailure p q truth s₀ r w) := by
  let m := ⨆ n, fullReferenceFiltration r w hr hw n
  have hε (n : ℕ) : Measurable[m] (fun ω =>
      closedResidual p q truth s₀ (fun j => r j ω) (fun j => w j ω) n) :=
    (@closed_residual_full_reference_adapted Ω mΩ p q truth s₀ r w hr hw n).mono (le_iSup _ n) le_rfl
  have hR (n : ℕ) : Measurable[m] (fun ω => ∑ j ∈ Finset.range n,
      closedResidual p q truth s₀ (fun j => r j ω) (fun j => w j ω) j^2) :=
    Finset.measurable_fun_sum _ (fun j _ => (hε j).pow_const 2)
  exact (@measurable_littleO_nat Ω m _ hR (fun _ => by simp)).compl

theorem closed_tracking_from_burst_recovery {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Countable I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n, Measurable (r n)) (hw : ∀ n, Measurable (w n))
    (D : I → Set Ω) (hD : ∀ i, MeasurableSet[⨆ n, fullReferenceFiltration r w hr hw n] (D i))
    (hcover : ∀ᵐ ω ∂μ, ∃ i, ω ∈ D i)
    (hlocal : ∀ i, ∀ᵐ ω ∂μ, ω ∈ closedTrackingFailure p q truth s₀ r w ∩ D i →
      ∃ times : ℕ → ℕ, Tendsto times atTop atTop ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ k in atTop, μ[(closedTrackingFailure p q truth s₀ r w ∩ D i).indicator (fun _ => (1:ℝ)) |
          fullReferenceFiltration r w hr hw (times k)] ω ≤ 3/4+e k) :
    ∀ᵐ ω ∂μ, (fun n => ∑ j ∈ Finset.range n,
      closedResidual p q truth s₀ (fun k => r k ω) (fun k => w k ω) j^2) =o[atTop] (fun n => (n:ℝ)) := by
  have hz := localized_recovery_null μ (fullReferenceFiltration r w hr hw) _ D
    (closed_tracking_failure_measurable p q truth s₀ r w hr hw) hD hcover (3/4) (by norm_num) hlocal
  have hn : ∀ᵐ ω ∂μ, ω ∉ closedTrackingFailure p q truth s₀ r w := by
    simpa only [ae_iff,not_not] using hz
  filter_upwards [hn] with ω hω
  simpa only [closedTrackingFailure,Set.mem_setOf_eq,not_not] using hω

end GramCov
