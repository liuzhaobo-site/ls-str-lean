import Paper.SourceFirGlobalRecovery
import Paper.SourcePerformanceReduction
import LegacyPaper002.GenuineNoise
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Asymptotics Set Paper002 Paper002.Moment
open GramCov.GrowthState Paper002.Moment.FirStoppedScore
open scoped ProbabilityTheory ENNReal Topology BigOperators Classical
namespace GramCov.FirCooling
universe u

-- main.tex:183-195,350-366. All three original main conclusions in the genuine FIR branch.
theorem source_fir_main_performance
    (guo : Paper002.Moment.GuoGlobal.GuoRegularizedLSBounds.{u}) (guoFixed : GuoRegularizedFixedPrior.{u})
    (q : ℕ) (b : Vec (q+1))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s_init : Paper002.ClosedState 0 q) (hI : s_init.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hmean : ∀j,μ[w j|fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,positiveConditionalMoment (fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (fullReferenceFiltration r w hr hw j) μ
      (fun x=>ENNReal.ofReal (|w j x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hdefined : ∀ᵐω∂μ,∀j,Paper002.closedGain 0 q
      (Paper002.closedRun 0 q (Fin.append (fun i : Fin 0=>Fin.elim0 i) b) s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0) :
    let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
    ∀ᵐω∂μ,
      ((fun n=>∑j∈Finset.range n,(Paper002.closedResidual 0 q truth s_init (fun j=>r j ω) (fun j=>w j ω) j)^2)
        =o[atTop](fun n=>(n:ℝ))) ∧
      (Paper002.regressorEnergy (Paper002.closedTrajectory 0 q truth s_init (fun j=>r j ω) (fun j=>w j ω))
        =O[atTop](fun n=>(n:ℝ))) ∧
      (let e:=fun n=>(∑j∈Finset.range n,
        (((Paper002.closedRun 0 q truth s_init (fun j=>r j ω) (fun j=>w j ω) j).2.1 0)^2+
          (Paper002.closedInput 0 q (Paper002.closedRun 0 q truth s_init (fun j=>r j ω) (fun j=>w j ω) j) (r j ω))^2))/(n:ℝ)
       ∃K : ℝ,0<K ∧ IsBoundedUnder (·≤·) atTop e ∧ limsup e atTop≤K) ∧
      Tendsto (fun n=>(∑j∈Finset.range n,
        ((Paper002.closedRun 0 q truth s_init (fun j=>r j ω) (fun j=>w j ω) (j+1)).2.1 0-r j ω)^2)/(n:ℝ))
        atTop (𝓝 (σ^2)) := by
  dsimp only
  let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
  have hcoeff : trueInputCoefficients 0 q truth=b:=by
    ext i
    simp only [trueInputCoefficients,truth,Fin.append_right]
  have hBactual : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients 0 q truth)).map Complex.ofRealHom).eval z≠0:=by
    simpa only [hcoeff] using hB
  have hRates:=source_fir_global_recovery guo guoFixed q b hB μ s_init hI r w hr hw σ ν hσ hν hmean hvar hhigh href hdefined
  have hR:=hRates.mono (fun ω hh=>hh.2)
  have hW:=Paper002.Moment.GenuineNoise.genuine_noise_square_strong_law μ (fullReferenceFiltration r w hr hw) w
    (fun n=>full_reference_innovation_measurable r w hr hw n) σ ν hσ hν hvar hhigh
  have hP:=GramCov.source_performance_reduction μ 0 q truth hBactual (fun _=>s_init) r w (σ^2) href hR hW
  exact hR.and hP
end GramCov.FirCooling
