import Paper.PredictableIsometry
import Paper.CrossSeries

set_option autoImplicit false
namespace GramCov
open MeasureTheory Filter
open scoped ProbabilityTheory BigOperators Topology

theorem predictable_score_series {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (a : ℕ → ℕ → Ω → ℝ) (w : ℕ → Ω → ℝ)
    (ha : ∀ t i, StronglyMeasurable[ℱ i] (a t i))
    (hab : ∀ t i, ∃ B, ∀ ω, ‖a t i ω‖ ≤ B)
    (hw : ∀ i, StronglyMeasurable[ℱ (i+1)] (w i))
    (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hmean : ∀ i, μ[w i | ℱ i] =ᵐ[μ] fun _ => 0)
    (variance L H D C K : ℝ) (hv : 0 ≤ variance) (hL : 1 ≤ L) (hH : L ≤ H)
    (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hvar : ∀ i, μ[fun ω => w i ω*w i ω | ℱ i] =ᵐ[μ] fun _ => variance)
    (henergy : ∀ t ω, (∑ i ∈ Finset.range t, a t i ω^2) ≤
      K^2*C*(D+Real.log (1+(t:ℝ)/H))/(L+t)^2) :
    let f := fun t ω => (∑ i ∈ Finset.range t, a t i ω*w i ω)^2
    (∀ᵐ ω ∂μ, Summable (fun t => f t ω)) ∧
    Integrable (fun ω => ∑' t, f t ω) μ ∧
    μ[fun ω => ∑' t, f t ω | ℱ 0] ≤ᵐ[μ]
      fun _ => 2*variance*K^2*C*(D+1)/L := by
  let f := fun t ω => (∑ i ∈ Finset.range t, a t i ω*w i ω)^2
  let b := fun t : ℕ => variance*(K^2*C*(D+Real.log (1+(t:ℝ)/H))/(L+t)^2)
  have hHp : 0 < H := by linarith
  have hfixed (t : ℕ) := predictable_score_square_bound μ ℱ (a t) w (ha t) (hab t) hw hL2 hmean
    variance (K^2*C*(D+Real.log (1+(t:ℝ)/H))/(L+t)^2) hv hvar t (henergy t)
  have hfi (t : ℕ) : Integrable (f t) μ := (hfixed t).1
  have hfn (t : ℕ) : 0 ≤ᵐ[μ] f t := Eventually.of_forall (fun ω => sq_nonneg _)
  have hbn (t : ℕ) : 0 ≤ b t := by
    dsimp [b]
    have hlog : 0 ≤ Real.log (1+(t:ℝ)/H) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    positivity
  have hbs : Summable b := by
    have hh := ((cross_series_bound L H D hL hH hD).1).mul_left (variance*K^2*C)
    convert hh using 1
    funext t
    dsimp [b]
    ring
  have hce (t : ℕ) : μ[f t | ℱ 0] ≤ᵐ[μ] fun _ => b t := (hfixed t).2
  have hIntegral : Summable (fun t => ∫ ω, f t ω ∂μ) := by
    apply Summable.of_nonneg_of_le (fun t => integral_nonneg_of_ae (hfn t)) _
      (hbs.mul_right (μ.real Set.univ))
    intro t
    rw [← integral_condExp (ℱ.le 0)]
    have hh := integral_mono_ae integrable_condExp (integrable_const (b t)) (hce t)
    simpa only [integral_const, smul_eq_mul, mul_comm] using hh
  have hI : Summable (fun t => ∫ ω, ‖f t ω‖ ∂μ) := by
    have he (t : ℕ) : (fun ω => ‖f t ω‖) = f t := by
      funext ω
      exact Real.norm_of_nonneg (sq_nonneg _)
    simpa only [he] using hIntegral
  have hseries := summable_integral_norm_series μ f hfi hI
  have hdom := conditional_series_domination (ℱ 0) μ (ℱ.le 0) f (fun t _ => b t)
    hfi hfn (fun t => integrable_const (b t)) (fun t => Eventually.of_forall (fun _ => hbn t))
    (Eventually.of_forall (fun _ => hbs)) (integrable_const _) hce
  refine ⟨hseries.1,hdom.1,?_⟩
  have hb : (∑' t, b t) ≤ 2*variance*K^2*C*(D+1)/L := by
    have he : b = fun t : ℕ => (variance*K^2*C)*((D+Real.log (1+(t:ℝ)/H))/(L+t)^2) := by
      funext t
      dsimp [b]
      ring
    rw [he,tsum_mul_left]
    have hh := mul_le_mul_of_nonneg_left (cross_series_bound L H D hL hH hD).2
      (by positivity : 0 ≤ variance*K^2*C)
    convert hh using 1 <;> ring
  filter_upwards [hdom.2] with ω hω
  exact hω.trans hb

end GramCov
