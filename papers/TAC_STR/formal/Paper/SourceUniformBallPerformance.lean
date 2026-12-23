import Paper.SourceCanonicalBall
import LegacyPaper002.GrowthNoise
import LegacyPaper002.GenuineNoise
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace GramCov.Nonexit
open Real Matrix Filter Asymptotics MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
  GramCov.GrowthState Paper002.Moment.GuoGlobal Paper002.Moment.GrowthNoise Paper002.Moment.GenuineNoise
open scoped BigOperators Topology ProbabilityTheory ENNReal
universe u

theorem source_uniform_parameter_nonexit_performance (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0) :
    ∃δ : ℝ,0<δ ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → Paper002.ClosedState p q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ)
    (hr : ∀ n, Measurable[F 0] (r n)) (hw : ∀ n, Measurable[F (n+1)] (w n))
    (hS : ∀ ω, (s₀ ω).1.2.PosDef) (σ ν : ℝ) (hσ : 0 < σ^2) (hν : 2 < ν)
    (hmean : ∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ n, positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2)) =ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω ≤ ENNReal.ofReal K)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀n,|r n ω|≤Y)
    (hdefined : ∀ᵐ ω ∂μ, ∀ n, Paper002.closedGain p q
      (Paper002.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) ≠ 0),
      ∀ᵐω∂μ,
      (∀n,‖WithLp.toLp 2 ((Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n).1.1-truth)‖≤δ)→
      (fun N=>∑j∈Finset.range N,(Paper002.closedResidual p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) j)^2)
        =o[atTop] (fun N=>(N:ℝ)) ∧
      regressorEnergy (Paper002.closedTrajectory p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω))
        =O[atTop] (fun N=>(N:ℝ)) ∧
      (let a:=fun N=>(∑j∈Finset.range N,
        (((Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) j).2.1 0)^2+
          (Paper002.closedInput p q (Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) j) (r j ω))^2))/(N:ℝ)
       ∃K : ℝ,0<K ∧ IsBoundedUnder (·≤·) atTop a ∧ limsup a atTop≤K) ∧
      Tendsto (fun N=>(∑j∈Finset.range N,
        ((Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) (j+1)).2.1 0-r j ω)^2)/(N:ℝ))
        atTop (nhds (σ^2)) := by
  obtain ⟨δ,hδ,hRates⟩:=source_parameter_ball_rates p q truth hB
  refine ⟨δ,hδ,?_⟩
  intro Ω mΩ μ inst F s₀ hs₀ r w hr hw hS σ ν hσ hν hmean hvar hhigh href hdefined
  let γ:=(2/ν+1)/2
  have hνpos : 0<ν:=by linarith
  have hdiv : 2/ν<1:=(div_lt_one hνpos).mpr hν
  have hγmin : 2/ν<γ:=by dsimp only [γ];linarith
  have hγ1 : γ<1:=by dsimp only [γ];linarith
  have hγ : 0≤γ:=(div_nonneg (by norm_num) hνpos.le).trans hγmin.le
  have hGuo:=closed_full_guo_bounds guo p q truth μ F s₀ hs₀ r w hr hw hS σ ν hσ hν hmean hvar hhigh hdefined
  have hPower:=reference_noise_global_power_bound μ F r w hw ν γ hν hγmin hhigh href
  have hNoise:=genuine_noise_square_strong_law μ F w hw σ ν hσ hν hvar hhigh
  filter_upwards [hGuo,hPower,hNoise,href,hdefined] with ω hg hp hn hrefω hgain
  intro hball
  obtain ⟨K,hK,hforce⟩:=hp
  obtain ⟨Y,hY⟩:=hrefω
  have hResult:=hRates (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) K γ Y (σ^2)
    (hS ω) hK.le hγ hγ1 hY hgain hball hforce hg.2 hn
  refine ⟨hResult.1,hResult.2,GramCov.source_residual_rate_stability p q truth hB
    (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) Y (σ^2) hY hResult.1 hn,?_⟩
  have ht:=GramCov.tracking_mean_of_residual_energy
    (fun j=>Paper002.closedResidual p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j)
    (fun j=>w j ω) (σ^2) hResult.1 hn
  have he (j : ℕ) :
      (Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) (j+1)).2.1 0-r j ω=
        Paper002.closedResidual p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j+w j ω:=by
    rw [Paper002.closed_output_equation,Paper002.closedResidual]
    ring
  simpa only [he] using ht

end GramCov.Nonexit
