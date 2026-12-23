import TAC.Noise
import TAC.Leverage
import LegacyPaper002.GenuineNoise
open Real Matrix MeasureTheory Filter Paper002 Paper002.Moment Paper002.Moment.BurstWindow
open scoped ProbabilityTheory ENNReal Topology
namespace TAC
-- main.tex 170–173 and 228–238. N complete windows, with arbitrary distinct lags.
theorem noise_direction_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀ n,Measurable[F (n+1)] (w n)) (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (hmean : ∀ n, μ[w n|F n] =ᵐ[μ] fun _ => 0)
    (d : ℕ) (hd : 0 < d) (τ : Fin d → ℕ) (hτ : Function.Injective τ) :
    ∀ᵐ ω ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (z u v : Vec d) (x y : ℕ → ℝ) (m : ℕ) (lag : Fin d → ℕ), (∀ i, lag i ≤ m) →
      (∀ j < N, (fun i => w (j + τ i) ω) ⬝ᵥ z =
        (∑ i, u i * x (m+j-lag i)) - ∑ i, v i * y (m+j-lag i)) →
      c * coordinateSquare z * N ≤ 2 * (coordinateSquare u * (d * ∑ j ∈ Finset.range (m+N), x j^2) +
        coordinateSquare v * (d * ∑ j ∈ Finset.range (m+N), y j^2)) := by
  have hwg (n : ℕ) : Measurable (w n) := (hw n).mono (F.le (n+1)) le_rfl
  let c := fun n => positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν))
  have hc : ∀ n,Measurable[F n] (c n) := fun n => positive_moment_measurable _ _ _
  have hv : ∀ n,μ[(fun ω => w n ω^2)|F n]=ᵐ[μ] fun _ => σ^2 := by
    intro n
    have hi := GenuineNoise.genuine_variance_integrable μ F (w n) (hwg n) n σ (hvar n)
    exact positive_constant_to_condExp (F n) μ (F.le n) (fun ω => w n ω^2)
      ((hwg n).pow_const 2) hi.2 (ae_of_all μ fun _ => sq_nonneg _) (σ^2) (sq_nonneg _) (hvar n)
  have hconditional : ∀ n S,MeasurableSet[F n] S →
      (∫⁻ ω in S,ENNReal.ofReal (|w n ω|^ν) ∂μ)≤∫⁻ ω in S,c n ω ∂μ := by
    intro n S hS
    exact (positive_moment_set_integral (F n) μ (F.le n) _
      (((continuous_abs.measurable.comp (hwg n)).pow_const ν).ennreal_ofReal) S hS).symm.le
  filter_upwards [forward_noise_covariance F w (σ^2) ν hσ hν hw hv hmean c hc hconditional hhigh] with ω h
  let M := fun N : ℕ => (N:ℝ)⁻¹ • GramCov.referenceGram
    (fun j : Fin N => fun i : Fin d => w (j.val + τ i) ω)
  let Q := σ^2 • (1 : Mat d)
  have hlim : Tendsto M atTop (𝓝 Q) :=
    finite_indexed_noise_gram_limit d τ hτ (fun n => w n ω) _ h
  obtain ⟨c,hc,hb⟩ := eventual_uniform_quadratic_lower hd M Q
    (Matrix.PosDef.one.smul hσ) hlim
  refine ⟨c,hc,?_⟩
  filter_upwards [hb,eventually_gt_atTop (0:ℕ)] with N hn hN
  intro z u v x y m lag hlag he
  refine direction_bound m N lag hlag x y (fun j => (fun i => w (j + τ i) ω) ⬝ᵥ z) u v _ ?_ he
  have hz := hn z
  simp only [M,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
    GramCov.reference_gram_quadratic,← coordinate_square_euclidean] at hz
  rw [← Fin.sum_univ_eq_sum_range]
  rw [inv_mul_eq_div] at hz
  exact (le_div_iff₀ (by positivity : (0:ℝ)<N)).mp hz
end TAC
