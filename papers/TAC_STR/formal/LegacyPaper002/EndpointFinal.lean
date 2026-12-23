import LegacyPaper002.EndpointClosure
import LegacyPaper002.GenuineNoise

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder BigOperators
namespace Paper002.Moment.EndpointFinal
open FirStoppedScore GuoGlobal GuoBursts GrowthProduct GrowthRLS GrowthApplication GrowthNoise
open GuoEndpoint EndpointProduct EndpointState EndpointApplication EndpointRates EndpointClosure GenuineNoise
universe u

theorem original_exception (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n,Measurable[F 0] (r n)) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hS : ∀ ω,(s₀ ω).1.2.PosDef) (σ ν γ η : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hγ : 2/ν<γ) (hγ1 : γ<1) (hη : 0<η)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ] fun _ => 0)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐ ω ∂μ,∃ Y : ℝ,∀ n,|r n ω|≤Y)
    (hdefined : ∀ᵐ ω ∂μ,∀ n,closedGain p q
      (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)≠0) :
    ∀ᵐ ω ∂μ,
      let φ := closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω)
      let run := fun n => closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let l := atTop ⊓ 𝓟 {N | η≤|closedGain p q (run N)-truth (Fin.natAdd p 0)|}
      (regressorEnergy φ =O[l] (fun n : ℕ => (n:ℝ))) ∧
      ((fun N => ∑ j ∈ Finset.range N,(closedResidual p q truth (s₀ ω)
        (fun j => r j ω) (fun j => w j ω) j)^2) =O[l] (fun n : ℕ => (n:ℝ)^γ)) ∧
      (prefixSquareMax φ =O[l] (fun n : ℕ => (n:ℝ)^γ)) ∧
      ((fun n => energy (run n).1.2 ((run n).1.1-truth)) =O[l] (fun n : ℕ => Real.log (n:ℝ))) := by
  let γ₀ := (2/ν+γ)/2
  have hγ₀min : 2/ν<γ₀ := by dsimp [γ₀];linarith
  have hγ₀γ : γ₀<γ := by dsimp [γ₀];linarith
  have hγ₀ : 0≤γ₀ := (div_nonneg (by norm_num) (by linarith : 0≤ν)).trans hγ₀min.le
  have hγ₀1 : γ₀<1 := hγ₀γ.trans hγ1
  have hguo := closed_full_guo_bounds guo p q truth μ F s₀ hs₀ r w hr hw hS σ ν hσ hν hmean hvar hhigh hdefined
  have hnoise := reference_noise_global_power_bound μ F r w hw ν γ₀ hν hγ₀min hhigh href
  have hslln := genuine_noise_square_strong_law μ F w hw σ ν hσ hν hvar hhigh
  filter_upwards [hguo,hnoise,hslln,href] with ω hg hn hs hrω
  obtain ⟨Y,hY⟩ := hrω
  obtain ⟨Cf,hCf,hforcing⟩ := hn
  exact actual_bad_endpoint_rates p q truth hB (s₀ ω) (hS ω)
    (fun j => r j ω) (fun j => w j ω) η Cf γ₀ γ Y (σ^2) hη hCf hγ₀ hγ₀1 hγ₀γ hY hs hg.1 hg.2 hforcing

theorem original_guo_applicability (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n,Measurable[F 0] (r n)) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hS : ∀ ω,(s₀ ω).1.2.PosDef) (σ ν γ η : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hγ : 2/ν<γ) (hγ1 : γ<1) (hη : 0<η)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ] fun _ => 0)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐ ω ∂μ,∃ Y : ℝ,∀ n,|r n ω|≤Y)
    (hdefined : ∀ᵐ ω ∂μ,∀ n,closedGain p q
      (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)≠0) :
    ∀ᵐ ω ∂μ,
      let φ := closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω)
      let run := fun n => closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let residual := closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω)
      let V := fun n => energy (run n).1.2 ((run n).1.1-truth)
      let l := atTop ⊓ 𝓟 {N | η≤|closedGain p q (run N)-truth (Fin.natAdd p 0)|}
      (∀ n,(run n).1.2 *ᵥ ((run n).1.1-truth)=
        (s₀ ω).1.2 *ᵥ ((s₀ ω).1.1-truth)+∑ j ∈ Finset.range n,w j ω • φ j) ∧
      (∀ n,V (n+1)=V n+w n ω^2-(residual n+w n ω)^2/(1+leverage (run n).1.2 (φ n))) ∧
      ((fun n => V n+coordinateSquare (run n).1.1)=O[atTop]
        (fun n => Real.log (Real.exp 1+regressorEnergy φ n))) ∧
      ((fun N => ∑ j ∈ Finset.range N,residual j^2/(1+leverage (run j).1.2 (φ j)))=O[atTop]
        (fun n => Real.log (Real.exp 1+regressorEnergy φ n))) ∧
      (regressorEnergy φ =O[l] (fun n : ℕ => (n:ℝ))) ∧
      ((fun N => ∑ j ∈ Finset.range N,residual j^2)=O[l] (fun n : ℕ => (n:ℝ)^γ)) ∧
      (prefixSquareMax φ =O[l] (fun n : ℕ => (n:ℝ)^γ)) ∧
      (V =O[l] (fun n : ℕ => Real.log (n:ℝ))) := by
  have he := original_exception guo p q truth hB μ F s₀ hs₀ r w hr hw hS σ ν γ η hσ hν hγ hγ1 hη hmean hvar hhigh href hdefined
  have hg := closed_full_guo_bounds guo p q truth μ F s₀ hs₀ r w hr hw hS σ ν hσ hν hmean hvar hhigh hdefined
  filter_upwards [he,hg,hdefined] with ω heω hgω hdω
  refine ⟨?_,?_,hgω.1,hgω.2,heω⟩
  · intro n
    exact closed_normal_equation p q truth (s₀ ω) (hS ω) (fun j => r j ω) (fun j => w j ω) n
  · intro n
    exact closed_energy_identity p q truth (s₀ ω) (hS ω) (fun j => r j ω) (fun j => w j ω) n (hdω n)

end Paper002.Moment.EndpointFinal
