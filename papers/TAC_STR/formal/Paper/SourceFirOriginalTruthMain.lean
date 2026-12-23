import Paper.SourceFirOriginalMain
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Asymptotics Set Paper002 Paper002.Moment
open GramCov.GrowthState Paper002.Moment.FirStoppedScore
open scoped ProbabilityTheory ENNReal Topology BigOperators Classical
namespace GramCov.FirCooling
universe u
-- main.tex:183-195. The original p=0 main statement accepts the actual full truth vector, so the final p split preserves the same original parameter object.
theorem source_fir_original_truth_main_performance
    (guo : Paper002.Moment.GuoGlobal.GuoRegularizedLSBounds.{u})
    (q : ℕ) (truth : Paper002.Vec (0+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (GramCov.GrowthState.trueInputCoefficients 0 q truth)).map Complex.ofRealHom).eval z≠0)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s_init : Paper002.ClosedState 0 q) (hI : s_init.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hmean : ∀j,μ[w j|Paper002.fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun x=>ENNReal.ofReal (|w j x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hdefined : ∀ᵐω∂μ,∀j,Paper002.closedGain 0 q
      (Paper002.closedRun 0 q truth s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0) :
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
  let b:=GramCov.GrowthState.trueInputCoefficients 0 q truth
  have ht : Fin.append (fun i : Fin 0=>Fin.elim0 i) b=truth := by
    funext i
    refine Fin.addCases (fun j=>Fin.elim0 j) (fun j=>?_) i
    simp only [Fin.append_right,b,GramCov.GrowthState.trueInputCoefficients]
  have hd : ∀ᵐω∂μ,∀j,Paper002.closedGain 0 q
      (Paper002.closedRun 0 q (Fin.append (fun i : Fin 0=>Fin.elim0 i) b) s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0 := by
    simpa only [ht] using hdefined
  have hh:=source_fir_original_main_performance guo q b hB μ s_init hI r w hr hw σ ν hσ hν hmean hvar hhigh href hd
  simpa only [ht] using hh
end GramCov.FirCooling
