import Paper.SourceOriginalLocalCapture
import Paper.SourceUniformRestartPerformance
set_option autoImplicit false
set_option maxHeartbeats 9000000
namespace GramCov.GlobalActual
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Asymptotics Paper002 Paper002.Moment
  GramCov.SourceWeak GramCov.FrozenTracking GramCov.FrozenDerivative GramCov.LocalEnergy
open scoped ProbabilityTheory ENNReal BigOperators Topology
universe u

-- main.tex:350-366. Actual canonical capture on a localized original path implies performance of the same continued model, using only original-mu well-definedness.
theorem source_actual_coupled_canonical_local_capture
    (guo : Paper002.Moment.GuoGlobal.GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) :
    ∃δ : ℝ,0<δ ∧ ∀{Ω : Type u}[mΩ : MeasurableSpace Ω](μ : Measure Ω)[IsProbabilityMeasure μ]
      (F : Filtration ℕ mΩ)(s_init : Paper002.ClosedState p q)(hI : s_init.1.2.PosDef)
      (r w : ℕ→Ω→ℝ)(hr : ∀j,Measurable[F 0] (r j))(hw : ∀j,Measurable[F (j+1)] (w j))
      (σ ν : ℝ)(hσ : 0<σ^2)(hν : 2<ν)
      (hmean : ∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)
      (hvar : ∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
      (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (F j) μ
        (fun x=>ENNReal.ofReal (|w j x|^ν)) ω≤ENNReal.ofReal K)
      (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
      (hdefined : ∀ᵐω∂μ,∀j,Paper002.closedGain p q
        (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0)(s : ℝ),
      ∀ᵐz∂μ.prod (signPathMeasure σ),∀b M N : ℕ,
      z.1∈momentLocalization μ F w s b→
      (∀j,‖WithLp.toLp 2 (coordinateVector (canonicalError p q m k truth
        (Paper002.closedRun p q truth s_init (fun l=>r l z.1)
          (fun l=>continuedNoise μ F w s M (ENNReal.ofReal (b:ℝ)) l z) (N+j)).1.1 Ac Bc S W hbij))‖≤δ)→
      let wc:=fun j=>continuedNoise μ F w s M (ENNReal.ofReal (b:ℝ)) j z
      let sN:=Paper002.closedRun p q truth s_init (fun j=>r j z.1) wc N
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth sN
        (fun j=>r (N+j) z.1) (fun j=>wc (N+j)))=O[atTop] (fun n=>(n:ℝ))) ∧
      ((fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth sN
        (fun l=>r (N+l) z.1) (fun l=>wc (N+l)) j)^2)=o[atTop] (fun n=>(n:ℝ))) := by
  obtain ⟨δ,hδ,hPerf⟩:=GramCov.Nonexit.source_uniform_canonical_restart_performance guo p q truth hB m k Ac Bc S W hbij
  refine ⟨δ,hδ,?_⟩
  intro Ω mΩ μ inst F s_init hI r w hr hw σ ν hσ hν hmean hvar hhigh href hdefined s
  let test:=fun estimate : Paper002.Vec (p+(q+1))=>
    ‖WithLp.toLp 2 (coordinateVector (canonicalError p q m k truth estimate Ac Bc S W hbij))‖≤δ
  have hP:=hPerf μ F (fun _=>s_init) measurable_const r w hr hw (fun _=>hI) σ ν hσ hν hmean hvar hhigh href hdefined
  have hOriginal : ∀ᵐω∂μ,∀N,
      (∀j,test (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) (N+j)).1.1)→
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth
        (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) N)
        (fun j=>r (N+j) ω) (fun j=>w (N+j) ω))=O[atTop] (fun n=>(n:ℝ))) ∧
      ((fun n=>∑j∈Finset.range n,(Paper002.closedResidual p q truth
        (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) N)
        (fun l=>r (N+l) ω) (fun l=>w (N+l) ω) j)^2)=o[atTop] (fun n=>(n:ℝ))):=by
    filter_upwards [hP] with ω hp
    intro N hb
    have hball (j : ℕ):=hb j
    have hlocal:=hp N (fun j=>by simpa only [GramCov.Restart.source_closed_run_restart] using hball j)
    exact ⟨hlocal.2.1,hlocal.1⟩
  exact source_original_local_performance_on_continued_capture μ F p q truth s_init r w σ s test hOriginal

end GramCov.GlobalActual
