import LegacyPaper002.GrowthApplication
import LegacyPaper002.GrowthNoise

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder BigOperators
namespace Paper002.Moment.GuoBurstsFinal
open FirStoppedScore GuoGlobal GuoBursts GrowthProduct GrowthRLS GrowthApplication GrowthNoise
universe u

theorem bursts_on_failure_path (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (Y Cf γ : ℝ) (hY : 0≤Y) (hCf : 0<Cf) (hγ : 0≤γ) (hγ1 : γ<1)
    (href : ∀ n,|r n|≤Y)
    (htotal : (fun n => energy (closedRun p q truth s₀ r w n).1.2
      ((closedRun p q truth s₀ r w n).1.1-truth)+coordinateSquare (closedRun p q truth s₀ r w n).1.1)
      =O[atTop] (fun n => Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) n)))
    (hweighted : (fun N => ∑ j ∈ Finset.range N,(closedResidual p q truth s₀ r w j)^2/
      (1+leverage (closedRun p q truth s₀ r w j).1.2 (closedTrajectory p q truth s₀ r w j)))
      =O[atTop] (fun n => Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) n)))
    (hforcing : ∀ n,r n^2+w n^2≤Cf*(1+(n:ℝ))^γ)
    (hfailure : ¬(fun N => ∑ j ∈ Finset.range N,(closedResidual p q truth s₀ r w j)^2)
      =o[atTop] (fun n : ℕ => (n:ℝ))) :
    ∃ᶠ n in atTop,
      |closedGain p q (closedRun p q truth s₀ r w n)-truth (Fin.natAdd p 0)|≥|truth (Fin.natAdd p 0)|/2 ∧
      (n:ℝ)^γ≤(closedInput p q (closedRun p q truth s₀ r w n) (r n))^2 := by
  by_contra hnot
  have hevent := Filter.not_frequently.mp hnot
  have hb : truth (Fin.natAdd p 0)≠0 := by
    have hz := hB 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero,GramCov.GrowthState.trueInputCoefficients] using hz
  have hest : (fun n => coordinateSquare (closedRun p q truth s₀ r w n).1.1) =O[atTop]
      (fun n => Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) n)) := by
    have hpart : (fun n => coordinateSquare (closedRun p q truth s₀ r w n).1.1) =O[atTop]
        (fun n => energy (closedRun p q truth s₀ r w n).1.2
          ((closedRun p q truth s₀ r w n).1.1-truth)+coordinateSquare (closedRun p q truth s₀ r w n).1.1) := by
      apply isBigO_of_le
      intro n
      have hE : 0≤energy (closedRun p q truth s₀ r w n).1.2
          ((closedRun p q truth s₀ r w n).1.1-truth) := by
        simpa only [energy,star_trivial] using
          (closed_information_positive p q truth s₀ hA₀ r w n).posSemidef.2
            ((closedRun p q truth s₀ r w n).1.1-truth)
      have hsq : 0≤coordinateSquare (closedRun p q truth s₀ r w n).1.1 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_of_nonneg hsq,Real.norm_of_nonneg (add_nonneg hE hsq)]
      linarith
    exact hpart.trans htotal
  have hbad : ∀ᶠ n in atTop,
      |closedGain p q (closedRun p q truth s₀ r w n)-truth (Fin.natAdd p 0)|≥|truth (Fin.natAdd p 0)|/2 →
      (closedInput p q (closedRun p q truth s₀ r w n) (r n))^2<(n:ℝ)^γ := by
    filter_upwards [hevent] with n hn hgain
    by_contra hh
    exact hn ⟨hgain,le_of_not_gt hh⟩
  obtain ⟨Cr,hCr,hreg⟩ := eventual_bad_input_ce_bound p q
    (fun n => closedRun p q truth s₀ r w n) r (truth (Fin.natAdd p 0)) Y γ hb hY hγ href hest hbad
  change ∀ n,coordinateSquare (closedTrajectory p q truth s₀ r w n)≤
    Cr*Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) n)*
      physicalHistorySquare p q (closedRun p q truth s₀ r w n)+Cr*(1+(n:ℝ))^γ at hreg
  obtain ⟨Cw,hCw,hwb⟩ := isBigO_global_bound _ _ (log_energy_one (closedTrajectory p q truth s₀ r w)) hweighted
  have hwb' (n : ℕ) : (∑ j ∈ Finset.range (n+1),(closedResidual p q truth s₀ r w j)^2/
      (1+leverage (closedRun p q truth s₀ r w j).1.2 (closedTrajectory p q truth s₀ r w j)))≤
      (Cw+1)*Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) (n+1)) := by
    exact ((le_abs_self _).trans (hwb (n+1))).trans
      (by nlinarith [log_energy_one (closedTrajectory p q truth s₀ r w) (n+1)])
  have hreg' (n : ℕ) : coordinateSquare (closedTrajectory p q truth s₀ r w n)≤
      (Cr+1)*Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) n)*
        physicalHistorySquare p q (closedRun p q truth s₀ r w n)+(Cr+1)*(1+(n:ℝ))^γ := by
    have hphys := physical_history_square_nonneg p q (closedRun p q truth s₀ r w n)
    have hlog := log_energy_one (closedTrajectory p q truth s₀ r w) n
    have hp := Real.rpow_nonneg (show (0:ℝ)≤1+(n:ℝ) by positivity) γ
    have hm := mul_nonneg (zero_le_one.trans hlog) hphys
    exact (hreg n).trans (by nlinarith)
  obtain ⟨a,ha,ha1,hmax⟩ := closed_growth_with_constants p q truth hB s₀ hA₀ r w
    (Cw+1) Cf (Cr+1) γ (by linarith) hCf (by linarith) hγ hγ1 hwb' hforcing hreg'
  apply hfailure
  apply sublinear_prefix_max_implies_sublinear_loss s₀.1.2
    (closedTrajectory p q truth s₀ r w) (closedResidual p q truth s₀ r w) hA₀ a ha ha1 hmax
  simpa only [closed_information] using hweighted

theorem original_bursts (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀ n,Measurable[F 0] (r n)) (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hS : ∀ ω,(s₀ ω).1.2.PosDef) (σ ν γ : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hγ : 2/ν<γ) (hγ1 : γ<1)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ] fun _ => 0)
    (hvar : ∀ n,positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (w n ω^2))=ᵐ[μ]
      fun _ => ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x => ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐ ω ∂μ,∃ Y : ℝ,∀ n,|r n ω|≤Y)
    (hdefined : ∀ᵐ ω ∂μ,∀ n,closedGain p q
      (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)≠0) :
    ∀ᵐ ω ∂μ,
      (¬(fun N => ∑ j ∈ Finset.range N,(closedResidual p q truth (s₀ ω)
        (fun j => r j ω) (fun j => w j ω) j)^2)=o[atTop] (fun n : ℕ => (n:ℝ))) →
      ∃ᶠ n in atTop,
        |closedGain p q (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)-truth (Fin.natAdd p 0)|≥
          |truth (Fin.natAdd p 0)|/2 ∧
        (n:ℝ)^γ≤(closedInput p q
          (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) (r n ω))^2 := by
  have hguo := closed_full_guo_bounds guo p q truth μ F s₀ hs₀ r w hr hw hS σ ν hσ hν hmean hvar hhigh hdefined
  have hnoise := reference_noise_global_power_bound μ F r w hw ν γ hν hγ hhigh href
  have hγ0 : 0≤γ := (div_nonneg (by norm_num) (by linarith : 0≤ν)).trans hγ.le
  filter_upwards [hguo,hnoise,href] with ω hg hn hrω
  obtain ⟨Y,hY⟩ := hrω
  obtain ⟨Cf,hCf,hforcing⟩ := hn
  exact bursts_on_failure_path p q truth hB (s₀ ω) (hS ω)
    (fun j => r j ω) (fun j => w j ω) Y Cf γ ((abs_nonneg _).trans (hY 0))
    hCf hγ0 hγ1 hY hg.1 hg.2 hforcing

end Paper002.Moment.GuoBurstsFinal
