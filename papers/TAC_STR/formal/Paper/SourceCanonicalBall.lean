import Paper.SourceBallApplication
import Paper.SourceCoordinateMatrix
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace GramCov.Nonexit
open Real Matrix Polynomial Filter Asymptotics MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
  GramCov.GrowthState GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking GramCov.LocalEnergy
  Paper002.Moment.GuoGlobal Paper002.Moment.GrowthNoise Paper002.Moment.GenuineNoise
open scoped BigOperators Topology ProbabilityTheory ENNReal
universe u

theorem source_canonical_error_physical_bound (p q m k : ℕ) (truth estimate : Vec (p+(q+1)))
    (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) :
    ‖WithLp.toLp 2 (estimate-truth)‖≤‖euclideanOperator (sourceCoordinateMatrix p q m k Ac Bc S W)‖*
      ‖WithLp.toLp 2 (coordinateVector (canonicalError p q m k truth estimate Ac Bc S W hbij))‖ := by
  have hn:=(euclideanOperator (sourceCoordinateMatrix p q m k Ac Bc S W)).le_opNorm
    (WithLp.toLp 2 (coordinateVector (canonicalError p q m k truth estimate Ac Bc S W hbij)))
  rwa [euclidean_operator_apply,source_coordinate_error_reconstruction] at hn

theorem source_canonical_nonexit_performance (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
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
      (Paper002.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) ≠ 0)
    (m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) :
    ∃δ : ℝ,0<δ ∧ ∀ᵐω∂μ,
      (∀n,‖WithLp.toLp 2 (coordinateVector (canonicalError p q m k truth
        (Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n).1.1 Ac Bc S W hbij))‖≤δ)→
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
  obtain ⟨δraw,hδraw,hPerf⟩:=source_parameter_nonexit_performance guo p q truth hB
    μ F s₀ hs₀ r w hr hw hS σ ν hσ hν hmean hvar hhigh href hdefined
  let K:=‖euclideanOperator (sourceCoordinateMatrix p q m k Ac Bc S W)‖
  let δ:=δraw/(K+1)
  have hK : 0≤K:=norm_nonneg _
  have hd : 0<K+1:=by linarith
  have hδ : 0<δ:=div_pos hδraw hd
  have hscale : K*δ≤δraw:=by
    have he : δ*(K+1)=δraw:=div_mul_cancel₀ _ hd.ne'
    nlinarith only [he,hδ.le]
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hPerf] with ω hω
  intro hball
  apply hω
  intro n
  have hn:=source_canonical_error_physical_bound p q m k truth
    (Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n).1.1 Ac Bc S W hbij
  exact hn.trans ((mul_le_mul_of_nonneg_left (hball n) hK).trans hscale)

end GramCov.Nonexit
