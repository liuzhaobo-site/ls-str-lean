import TAC.SectionIII
import Paper.SourcePerformanceReduction
import Paper.SourceTrackingEquivalence
import Paper.LiteratureGuoBounds
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TAC
open Real Matrix MeasureTheory Filter Asymptotics Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
universe u

-- main.tex 69–143. Open target.
def Performance : Prop :=
  ∀ {Ω : Type u} [_mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (truth : Vec (p+(q+1)))
    (_hPlantMin : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s_init : Paper002.ClosedState p q) (_hI : s_init.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ ν : ℝ) (_hσ : 0<σ^2) (_hν : 2<ν)
    (_hmean : ∀j,μ[w j|Paper002.fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (_hvar : ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (_hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (|w j ω|^ν)) ω≤ENNReal.ofReal K)
    (_href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (_hdefined : ∀ᵐω∂μ,∀j,Paper002.closedGain p q
      (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0),
    ∀ᵐω∂μ,
      ((fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j)^2)
        =o[atTop] logSq) ∧
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s_init (fun j=>r j ω) (fun j=>w j ω))
        =O[atTop] (fun n=>(n:ℝ))) ∧
      (let e:=fun n=>(∑j∈Finset.range n,
        (((Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j).2.1 0)^2+
          (Paper002.closedInput p q (Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j) (r j ω))^2))/(n:ℝ)
       ∃K : ℝ,0<K ∧ IsBoundedUnder (·≤·) atTop e ∧ limsup e atTop≤K) ∧
      Tendsto (fun n=>(∑j∈Finset.range n,
        ((Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) (j+1)).2.1 0-r j ω)^2)/(n:ℝ))
        atTop (𝓝 (σ^2))

-- main.tex 175–189. See also Paper002.closed_normal_equation and Paper002.closed_energy_identity.
theorem ls_rates
    {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (truth : Vec (p+(q+1)))
    (hPlantMin : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s_init : Paper002.ClosedState p q) (hI : s_init.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hmean : ∀j,μ[w j|Paper002.fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (|w j ω|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hdefined : ∀ᵐω∂μ,∀j,Paper002.closedGain p q
      (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0) :
    let run := fun n ω => closedRun p q truth s_init (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory p q truth s_init (fun j => r j ω) (fun j => w j ω)
    let ε := fun ω => closedResidual p q truth s_init (fun j => r j ω) (fun j => w j ω)
    ∀ᵐ ω ∂μ,
      (regressorEnergy (v ω) =O[atTop] (fun n => (n:ℝ)+∑ j ∈ Finset.range n, ε ω j^2)) ∧
      ((fun n => energy (run n ω).1.2 ((run n ω).1.1-truth)+
        ∑ j ∈ Finset.range n, ε ω j^2 / (1+leverage (run j ω).1.2 (v ω j))) =O[atTop]
        (fun n => Real.log (Real.exp 1+regressorEnergy (v ω) n))) := by
  intro run v ε
  have hg := GuoGlobal.closed_full_reference_guo_bounds GramCov.LiteratureGuo.guo_regularized_bounds
    p q truth s_init hI μ r w hr hw σ ν hσ hν hmean hvar hhigh hdefined
  have hwF := full_reference_innovation_measurable r w hr hw
  have hW := GenuineNoise.genuine_noise_square_strong_law μ _ w hwF σ ν hσ hν hvar hhigh
  filter_upwards [hg,href,hW] with ω hh hy hw'
  obtain ⟨Y,hY⟩ := hy
  obtain ⟨J,hJ,hWb⟩ := EndpointRates.noise_sum_linear_bound (fun j => w j ω) _ hw'
  obtain ⟨K,hK,hb⟩ := GramCov.GrowthState.closed_regressor_energy_control p q truth hPlantMin
    s_init (fun j => r j ω) (fun j => w j ω) Y hY
  constructor
  · apply IsBigO.of_bound (K*(2+2*J))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 ≤ regressorEnergy (v ω) n :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have he : 0 ≤ ∑ j ∈ Finset.range n, ε ω j^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg (add_nonneg (Nat.cast_nonneg n) he),mul_assoc]
    refine (hb n).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    dsimp only [ε] at he
    nlinarith [hWb n,mul_le_mul_of_nonneg_left hn' hJ.le,mul_nonneg hJ.le he]
  · refine IsBigO.add (IsBigO.trans (isBigO_of_le atTop ?_) hh.1) hh.2
    intro n
    have hp := closed_information_positive p q truth s_init hI (fun j => r j ω) (fun j => w j ω) n
    have he : 0 ≤ energy (run n ω).1.2 ((run n ω).1.1-truth) := by
      simpa [energy,run] using hp.posSemidef.2 ((run n ω).1.1-truth)
    rw [Real.norm_of_nonneg he]
    have hx : 0 ≤ coordinateSquare (run n ω).1.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact (le_add_of_nonneg_right hx).trans (le_abs_self _)

-- main.tex 145–157. The sharper remainder, conditional on the residual rate.
theorem tracking_remainder {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (e w : ℕ → Ω → ℝ) (σ : ℝ) (hσ : 0 < σ^2)
    (he : ∀ n, Measurable[F n] (e n))
    (hw : ∀ n, Measurable[F (n+1)] (w n))
    (hmean : ∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (w n ω^2)) =ᵐ[μ] fun _ => ENNReal.ofReal (σ^2)) :
    ∀ᵐ ω ∂μ, (fun n => ∑ j ∈ Finset.range n, e j ω ^ 2) =o[atTop] logSq →
      (fun n => (∑ j ∈ Finset.range n, (e j ω + w j ω)^2)/(n:ℝ) -
        (∑ j ∈ Finset.range n, w j ω^2)/(n:ℝ)) =o[atTop] (fun n => logSq n / n) := by
  have hv : ∀ n, μ[(fun ω => w n ω^2) | F n] =ᵐ[μ] fun _ => σ^2 := by
    intro n
    have hwg : Measurable (w n) := (hw n).mono (F.le (n+1)) le_rfl
    have hi := GenuineNoise.genuine_variance_integrable μ F (w n) hwg n σ (hvar n)
    exact positive_constant_to_condExp (F n) μ (F.le n) _
      (hwg.pow_const 2) hi.2 (ae_of_all μ fun _ => sq_nonneg _) (σ^2) (sq_nonneg _) (hvar n)
  filter_upwards [GramCov.TrackingEquivalence.predictable_cross_relative_bound
    μ F e w (σ^2) hσ he hw hmean hv] with ω h
  obtain ⟨K,hK⟩ := h
  intro hr
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [hr.def (show 0 < c/4 by positivity),
    logSq_diverges.eventually (eventually_ge_atTop (2*(K:ℝ)/c))] with n hn hl
  have hp : 0 ≤ logSq n := sq_nonneg _
  have hR : 0 ≤ ∑ j ∈ Finset.range n, e j ω ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg hR,Real.norm_of_nonneg hp] at hn
  rw [← sub_div,Real.norm_eq_abs,abs_div,abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg n),
    Real.norm_of_nonneg (div_nonneg hp (Nat.cast_nonneg n)),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  have hid : (∑ j ∈ Finset.range n, (e j ω + w j ω)^2) - (∑ j ∈ Finset.range n, w j ω^2) =
      (∑ j ∈ Finset.range n, e j ω^2) + ∑ j ∈ Finset.range n, 2*e j ω*w j ω := by
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hR]
  nlinarith [(div_le_iff₀ hc).mp hl,hK n]

-- Theorem 1, lines 137–143. Reduction to the new rate only.
theorem reduction (hRate :

  ∀ {Ω : Type u} [_mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (truth : Vec (p+(q+1)))
    (_hPlantMin : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s_init : Paper002.ClosedState p q) (_hI : s_init.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ ν : ℝ) (_hσ : 0<σ^2) (_hν : 2<ν)
    (_hmean : ∀j,μ[w j|Paper002.fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (_hvar : ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (_hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (|w j ω|^ν)) ω≤ENNReal.ofReal K)
    (_href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (_hdefined : ∀ᵐω∂μ,∀j,Paper002.closedGain p q
      (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0),
    ∀ᵐω∂μ,
      ((fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j)^2)
        =o[atTop] logSq)) : Performance.{u} := by
  intro Ω m μ inst p q truth hB s hI r w hr hw σ ν hσ hν hm hv hh href hd
  have h := hRate μ p q truth hB s hI r w hr hw σ ν hσ hν hm hv hh href hd
  have hW := GenuineNoise.genuine_noise_square_strong_law μ _ w
    (full_reference_innovation_measurable r w hr hw) σ ν hσ hν hv hh
  have hp := GramCov.source_performance_reduction μ p q truth hB (fun _ => s) r w (σ^2)
    href (h.mono fun _ he => he.trans logSq_sublinear) hW
  filter_upwards [h,hp] with ω h1 h2 using ⟨h1,h2⟩
end TAC
