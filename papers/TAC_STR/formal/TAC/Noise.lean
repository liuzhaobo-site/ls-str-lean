import Paper.BurstNoiseGram
import LegacyPaper002.GenuineNoise
open Real Matrix MeasureTheory Filter Paper002 Paper002.Moment Paper002.Moment.BurstWindow
open scoped ProbabilityTheory ENNReal Topology
namespace TAC
-- main.tex 170–173. N complete windows, with arbitrary distinct lags.
theorem uniform_noise {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀ n,Measurable[F (n+1)] (w n)) (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (hmean : ∀ n, μ[w n|F n] =ᵐ[μ] fun _ => 0)
    (d : ℕ) (τ : Fin d → ℕ) (hτ : Function.Injective τ) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x : Vec d, coordinateSquare x = 1 →
      |(N:ℝ)⁻¹ * (∑ j : Fin N, ((fun i => w (j.val + τ i) ω) ⬝ᵥ x)^2) - σ^2| ≤ ε := by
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
  have hcont := ((GramCov.AuxiliaryScore.euclidean_operator_continuous d).tendsto Q).comp hlim
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hcont ε hε] with N hN
  change dist (GramCov.euclideanOperator (M N)) (GramCov.euclideanOperator Q) < ε at hN
  have hr := hN
  rw [dist_eq_norm,← GramCov.euclidean_operator_sub] at hN
  rw [dist_comm,dist_eq_norm,← GramCov.euclidean_operator_sub] at hr
  intro x hx
  have h1 := GramCov.euclidean_inner_operator_bound _ ε hN.le (WithLp.toLp 2 x)
  have h2 := GramCov.euclidean_inner_operator_bound _ ε hr.le (WithLp.toLp 2 x)
  have hxx : x ⬝ᵥ x = 1 := by simpa [coordinateSquare,dotProduct,sq] using hx
  have hnorm := (coordinate_square_euclidean x).symm.trans hx
  simp only [GramCov.euclidean_inner_action,Matrix.sub_mulVec,dotProduct_sub,
    hnorm,mul_one,M,Q,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,Matrix.one_mulVec,hxx,
    GramCov.reference_gram_quadratic] at h1 h2
  exact abs_le.mpr ⟨by linarith,h1⟩
end TAC
