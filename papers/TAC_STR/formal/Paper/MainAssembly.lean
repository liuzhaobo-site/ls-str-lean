import Paper.FirstExit
import Paper.GlobalAssembly
import Paper.RecoveryEvents
import Paper.TrackingMean

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ProbabilityTheory Topology BigOperators

theorem conditional_disjoint_sum_le_one {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E S : Set Ω) (hE : MeasurableSet E) (hS : MeasurableSet S)
    (hdisjoint : ∀ᵐ ω ∂μ, ω ∈ E → ω ∉ S) :
    (fun ω => μ[E.indicator (fun _ => (1:ℝ)) | m] ω+
      μ[S.indicator (fun _ => (1:ℝ)) | m] ω) ≤ᵐ[μ] (fun _ => 1) := by
  classical
  have hiE : Integrable (E.indicator (fun _ => (1:ℝ))) μ := (integrable_const 1).indicator hE
  have hiS : Integrable (S.indicator (fun _ => (1:ℝ))) μ := (integrable_const 1).indicator hS
  have hp : E.indicator (fun _ => (1:ℝ))+S.indicator (fun _ => (1:ℝ)) ≤ᵐ[μ] (fun _ => 1) := by
    filter_upwards [hdisjoint] with ω hω
    by_cases he : ω ∈ E
    · simp [he,hω he]
    · by_cases hs : ω ∈ S <;> simp [he,hs]
  have hh := condExp_mono (m := m) (hiE.add hiS) (integrable_const 1) hp
  filter_upwards [hh,condExp_add hiE hiS m] with ω hh he
  simpa only [he,condExp_const hm,Pi.add_apply] using hh

noncomputable def closedRandomTrackingFailure {Ω : Type*} (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω → ClosedState p q) (r w : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ¬ (fun n => ∑ j ∈ Finset.range n,
    closedResidual p q truth (s₀ ω) (fun k => r k ω) (fun k => w k ω) j^2) =o[atTop] (fun n => (n:ℝ))}

theorem closed_random_residual_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[ℱ 0] s₀) (r w : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable[ℱ 0] (r j)) (hw : ∀ j, Measurable[ℱ (j+1)] (w j)) (n : ℕ) :
    Measurable[ℱ n] (fun ω => closedResidual p q truth (s₀ ω) (fun k => r k ω) (fun k => w k ω) n) := by
  have hphi := @measurable_closed_phi Ω (ℱ n) p q _ _
    (closed_random_initial_adapted ℱ p q truth s₀ hs₀ r w hr hw n)
    ((hr n).mono (ℱ.mono (Nat.zero_le n)) le_rfl)
  exact (@measurable_dot_product Ω (ℱ n) _ _ (fun _ => truth) hphi measurable_const).sub
    ((hr n).mono (ℱ.mono (Nat.zero_le n)) le_rfl)

theorem closed_random_tracking_failure_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[ℱ 0] s₀) (r w : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable[ℱ 0] (r j)) (hw : ∀ j, Measurable[ℱ (j+1)] (w j)) :
    MeasurableSet[⨆ n, ℱ n] (closedRandomTrackingFailure p q truth s₀ r w) := by
  let m := ⨆ n, ℱ n
  have hR (n : ℕ) : Measurable[m] (fun ω => ∑ j ∈ Finset.range n,
      closedResidual p q truth (s₀ ω) (fun k => r k ω) (fun k => w k ω) j^2) := by
    apply Finset.measurable_fun_sum
    intro j _
    exact ((@closed_random_residual_adapted Ω mΩ ℱ p q truth s₀ hs₀ r w hr hw j).mono
      (le_iSup _ j) le_rfl).pow_const 2
  exact (@measurable_littleO_nat Ω m _ hR (fun _ => by simp)).compl

-- The local success estimates and noise-square strong law are explicit inputs.
-- This is the global implication, not a proof of those source obligations.
theorem closed_optimality_from_local_success {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Countable I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[ℱ 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable[ℱ 0] (r j)) (hw : ∀ j, Measurable[ℱ (j+1)] (w j))
    (D : I → Set Ω) (hD : ∀ i, MeasurableSet[⨆ n, ℱ n] (D i))
    (hcover : ∀ᵐ ω ∂μ, ∃ i, ω ∈ D i)
    (S : I → ℕ → Set Ω) (hS : ∀ i n, MeasurableSet (S i n))
    (hdisjoint : ∀ i n, ∀ᵐ ω ∂μ, ω ∈ closedRandomTrackingFailure p q truth s₀ r w ∩ D i → ω ∉ S i n)
    (hlocal : ∀ i, ∀ᵐ ω ∂μ, ω ∈ closedRandomTrackingFailure p q truth s₀ r w ∩ D i →
      ∃ times : ℕ → ℕ, Tendsto times atTop atTop ∧ ∀ᶠ k in atTop,
        (9/32:ℝ) ≤ μ[(S i (times k)).indicator (fun _ => (1:ℝ)) | ℱ (times k)] ω)
    (v : ℝ) (hW : ∀ᵐ ω ∂μ, Tendsto (fun N => (∑ j ∈ Finset.range N, w j ω^2)/(N:ℝ)) atTop (𝓝 v)) :
    ∀ᵐ ω ∂μ,
      ((fun N => ∑ j ∈ Finset.range N,
        closedResidual p q truth (s₀ ω) (fun k => r k ω) (fun k => w k ω) j^2) =o[atTop] (fun N => (N:ℝ))) ∧
      Tendsto (fun N => (∑ j ∈ Finset.range N,
        ((closedRun p q truth (s₀ ω) (fun k => r k ω) (fun k => w k ω) (j+1)).2.1 0-r j ω)^2)/(N:ℝ))
        atTop (𝓝 v) := by
  let E := closedRandomTrackingFailure p q truth s₀ r w
  have hE := closed_random_tracking_failure_measurable ℱ p q truth s₀ hs₀ r w hr hw
  have hsup : (⨆ n, ℱ n)≤mΩ := iSup_le (fun n => ℱ.le n)
  have hbound (i : I) : ∀ᵐ ω ∂μ, ∀ n,
      μ[(E∩D i).indicator (fun _ => (1:ℝ)) | ℱ n] ω+
      μ[(S i n).indicator (fun _ => (1:ℝ)) | ℱ n] ω ≤ 1 := by
    apply ae_all_iff.mpr
    intro n
    exact conditional_disjoint_sum_le_one (ℱ n) μ (ℱ.le n) _ _
      (hsup _ (hE.inter (hD i))) (hS i n) (hdisjoint i n)
  have hz : μ E=0 := by
    apply localized_recovery_null μ ℱ E D hE hD hcover (3/4) (by norm_num)
    intro i
    filter_upwards [hbound i,hlocal i] with ω hb hl
    intro he
    obtain ⟨times,ht,hs⟩ := hl he
    refine ⟨times,ht,fun _ => 0,tendsto_const_nhds,?_⟩
    filter_upwards [hs] with k hk
    have hh := hb (times k)
    linarith
  have hR : ∀ᵐ ω ∂μ, (fun N => ∑ j ∈ Finset.range N,
      closedResidual p q truth (s₀ ω) (fun k => r k ω) (fun k => w k ω) j^2) =o[atTop] (fun N => (N:ℝ)) := by
    have hn : ∀ᵐ ω ∂μ, ω ∉ E := by simpa only [ae_iff,not_not] using hz
    filter_upwards [hn] with ω hω
    simpa only [E,closedRandomTrackingFailure,Set.mem_setOf_eq,not_not] using hω
  exact hR.and (closed_tracking_mean_of_residual_rate μ p q truth s₀ r w v hR hW)

end GramCov
