import Paper.SourceOriginalMainData
import Paper.SourceActualCanonicalArxMain
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace GramCov.GlobalActual
open Real Matrix Polynomial PowerSeries MeasureTheory ProbabilityTheory Filter Asymptotics Paper002 Paper002.Moment
open GramCov.RecordMeasure GramCov.SourceWeak GramCov.LocalEnergy GramCov.FrozenDerivative GramCov.FrozenTracking
open Paper002.Moment.BurstWindow Paper002.Moment.GuoGlobal
open scoped BigOperators ProbabilityTheory ENNReal Topology
universe u
-- main.tex:150-195,350-365. Only original ARX plant/noise/reference/initialization assumptions and the two accepted original literature premises remain public.
theorem source_original_arx_main (guo : GuoRegularizedLSBounds.{u})
    {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (hp : 1≤p) (truth : Vec (p+(q+1)))
    (hPlantMin : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (hPlantTight : (impulseOutputPolynomial p q truth≠0 ∧ (impulseOutputPolynomial p q truth).natDegree=p) ∨
      (impulseInputPolynomial p q truth).natDegree=q)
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
      (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0)
    (hTropp : ∀N : ℕ,∀i : Fin (p+(q+1)-1),NormalizedMatrixLowerBound (μ.prod (signPathMeasure σ))
      (residueFiltration (GramCov.shiftedFiltration (productFiltration
        (Paper002.fullReferenceFiltration r w hr hw) signFiltration) N)
        ((2*(p+(q+1)))-(p+(q+1)-1)+i.val) (p+(q+1)-1)) ((p+(q+1))+1)) :
    ∀ᵐω∂μ,
      ((fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j)^2)
        =o[atTop] (fun n=>(n:ℝ))) ∧
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s_init (fun j=>r j ω) (fun j=>w j ω))
        =O[atTop] (fun n=>(n:ℝ))) ∧
      (let e:=fun n=>(∑j∈Finset.range n,
        (((Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j).2.1 0)^2+
          (Paper002.closedInput p q (Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j) (r j ω))^2))/(n:ℝ)
       ∃K : ℝ,0<K ∧ IsBoundedUnder (·≤·) atTop e ∧ limsup e atTop≤K) ∧
      Tendsto (fun n=>(∑j∈Finset.range n,
        ((Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) (j+1)).2.1 0-r j ω)^2)/(n:ℝ))
        atTop (𝓝 (σ^2)) := by
  obtain ⟨a,k,D,Ac,Bc,S,W,cP,hD,hDdeg,hmodelA,hmodelB,hcop,hAc,hBc,hA,hB,htight,hsize,hTrueA,hTrueB,hmin,hS,hW,hcP⟩:=
    source_original_arx_main_data p q truth hp hPlantMin hPlantTight (σ^2) hσ
  have hdim : (a+1)+(k+1)+1=(p+(q+1))+1 := by omega
  have hTroppCanonical : ∀N : ℕ,∀i : Fin (p+(q+1)-1),NormalizedMatrixLowerBound (μ.prod (signPathMeasure σ))
      (residueFiltration (GramCov.shiftedFiltration (productFiltration
        (Paper002.fullReferenceFiltration r w hr hw) signFiltration) N)
        ((2*(p+(q+1)))-(p+(q+1)-1)+i.val) (p+(q+1)-1)) ((a+1)+(k+1)+1) := by
    intro N i
    simpa only [hdim] using hTropp N i
  exact source_actual_canonical_arx_main guo μ p q a k hp truth D Ac Bc hD hDdeg hmodelA hmodelB
    hcop hAc hBc hA hB htight hsize hTrueA hTrueB hmin S hS W hW cP hcP
    s_init hI r w hr hw σ ν hσ hν hmean hvar hhigh href hdefined hTroppCanonical
end GramCov.GlobalActual
