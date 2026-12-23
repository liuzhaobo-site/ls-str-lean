import Paper.TrackingReverse
import LegacyPaper002.GenuineNoise

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace GramCov.TrackingEquivalence
open MeasureTheory Filter Asymptotics Paper002
open scoped ProbabilityTheory Topology BigOperators

theorem objective_iff_tracking_limit (t q : ℕ → ℝ) (v : ℝ)
    (hq : Tendsto q atTop (𝓝 v)) :
    Tendsto (fun N => t N-q N) atTop (𝓝 0) ↔ Tendsto t atTop (𝓝 v) := by
  constructor
  · intro h
    have he := h.add hq
    simpa only [sub_add_cancel,zero_add] using he
  · intro h
    simpa only [sub_self] using h.sub hq

theorem predictable_tracking_iff_residual_rate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (e w : ℕ → Ω → ℝ) (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (he : ∀ n, Measurable[F n] (e n))
    (hw : ∀ n, Measurable[F (n+1)] (w n))
    (hmean : ∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (w n ω^2)) =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ
        (fun x => ENNReal.ofReal (|w n x|^ν)) ω ≤ ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun N => (∑ j ∈ Finset.range N, (e j ω+w j ω)^2)/(N:ℝ))
        atTop (𝓝 (σ^2)) ↔
      (fun N => ∑ j ∈ Finset.range N, e j ω^2) =o[atTop] (fun N => (N:ℝ)) := by
  have hv : ∀ n, μ[(fun ω => w n ω^2) | F n] =ᵐ[μ] fun _ => σ^2 := by
    intro n
    have hwg : Measurable (w n) := (hw n).mono (F.le (n+1)) le_rfl
    have hi := Paper002.Moment.GenuineNoise.genuine_variance_integrable μ F (w n) hwg n σ (hvar n)
    exact Paper002.positive_constant_to_condExp (F n) μ (F.le n) _
      (hwg.pow_const 2) hi.2 (ae_of_all μ fun _ => sq_nonneg _) (σ^2) (sq_nonneg _) (hvar n)
  have hW := Paper002.Moment.GenuineNoise.genuine_noise_square_strong_law μ F w hw σ ν
    hσ hν hvar hhigh
  have hcross := predictable_cross_relative_bound μ F e w (σ^2) hσ he hw hmean hv
  filter_upwards [hW,hcross] with ω hW hc
  constructor
  · intro ht
    obtain ⟨R,hR⟩ := hc
    exact residual_rate_of_tracking_mean (fun j => e j ω) (fun j => w j ω) (σ^2) R hR hW ht
  · intro hR
    exact GramCov.tracking_mean_of_residual_energy (fun j => e j ω) (fun j => w j ω)
      (σ^2) hR hW

theorem source_original_tracking_equivalences {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s_init : Paper002.ClosedState p q) (r w : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j))
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hmean : ∀ j, μ[w j | Paper002.fullReferenceFiltration r w hr hw j] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ j, positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω => ENNReal.ofReal (w j ω^2)) =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0≤K ∧ ∀ j,
      positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
        (fun x => ENNReal.ofReal (|w j x|^ν)) ω ≤ ENNReal.ofReal K) :
    ∀ᵐ ω ∂μ,
      let t := fun N => (∑ j ∈ Finset.range N,
        ((Paper002.closedRun p q truth s_init (fun j => r j ω) (fun j => w j ω) (j+1)).2.1 0-r j ω)^2)/(N:ℝ)
      let b := fun N => (∑ j ∈ Finset.range N, w j ω^2)/(N:ℝ)
      let R := fun N => ∑ j ∈ Finset.range N,
        (Paper002.closedResidual p q truth s_init (fun j => r j ω) (fun j => w j ω) j)^2
      ((Tendsto (fun N => t N-b N) atTop (𝓝 0)) ↔ R =o[atTop] (fun N => (N:ℝ))) ∧
      ((Tendsto t atTop (𝓝 (σ^2))) ↔ R =o[atTop] (fun N => (N:ℝ))) := by
  let F := Paper002.fullReferenceFiltration r w hr hw
  let e := fun j ω => Paper002.closedResidual p q truth s_init (fun j => r j ω) (fun j => w j ω) j
  have he (j : ℕ) : Measurable[F j] (e j) :=
    Paper002.closed_residual_adapted p q truth s_init r w hr hw j
  have hwF (j : ℕ) : Measurable[F (j+1)] (w j) :=
    Paper002.full_reference_innovation_measurable r w hr hw j
  have hiff := predictable_tracking_iff_residual_rate μ F e w σ ν hσ hν he hwF hmean hvar hhigh
  have hW := Paper002.Moment.GenuineNoise.genuine_noise_square_strong_law μ F w hwF σ ν
    hσ hν hvar hhigh
  filter_upwards [hiff,hW] with ω hiff hW
  have hout (j : ℕ) :
      (Paper002.closedRun p q truth s_init (fun j => r j ω) (fun j => w j ω) (j+1)).2.1 0-r j ω =
        e j ω+w j ω := by
    rw [Paper002.closed_output_equation]
    dsimp only [e,Paper002.closedResidual]
    ring
  dsimp only
  have hequiv := objective_iff_tracking_limit
    (fun N => (∑ j ∈ Finset.range N, (e j ω+w j ω)^2)/(N:ℝ))
    (fun N => (∑ j ∈ Finset.range N, w j ω^2)/(N:ℝ)) (σ^2) hW
  simp_rw [hout]
  exact ⟨hequiv.trans hiff,hiff⟩

end GramCov.TrackingEquivalence
