import Paper.SourceUniformCanonicalPerformance
import Paper.SourceRestartModel
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace GramCov.Nonexit
open Real Matrix Polynomial Filter Asymptotics MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
  GramCov.GrowthState GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking GramCov.LocalEnergy
  Paper002.Moment.GuoGlobal Paper002.Moment.GrowthNoise Paper002.Moment.GenuineNoise
open scoped BigOperators Topology ProbabilityTheory ENNReal
universe u

theorem source_uniform_canonical_restart_performance (guo : GuoRegularizedLSBounds.{u})
    (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) :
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
      ∀ᵐω∂μ,∀N0 : ℕ,
      let sN:=fun ω=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N0
      let rN:=fun j ω=>r (N0+j) ω
      let wN:=fun j ω=>w (N0+j) ω
      (∀n,‖WithLp.toLp 2 (coordinateVector (canonicalError p q m k truth
        (Paper002.closedRun p q truth (sN ω) (fun j=>rN j ω) (fun j=>wN j ω) n).1.1 Ac Bc S W hbij))‖≤δ)→
      (fun N=>∑j∈Finset.range N,(Paper002.closedResidual p q truth (sN ω) (fun j=>rN j ω) (fun j=>wN j ω) j)^2)
        =o[atTop] (fun N=>(N:ℝ)) ∧
      regressorEnergy (Paper002.closedTrajectory p q truth (sN ω) (fun j=>rN j ω) (fun j=>wN j ω))
        =O[atTop] (fun N=>(N:ℝ)) ∧
      (let a:=fun N=>(∑j∈Finset.range N,
        (((Paper002.closedRun p q truth (sN ω) (fun j=>rN j ω) (fun j=>wN j ω) j).2.1 0)^2+
          (Paper002.closedInput p q (Paper002.closedRun p q truth (sN ω) (fun j=>rN j ω) (fun j=>wN j ω) j) (rN j ω))^2))/(N:ℝ)
       ∃K : ℝ,0<K ∧ IsBoundedUnder (·≤·) atTop a ∧ limsup a atTop≤K) ∧
      Tendsto (fun N=>(∑j∈Finset.range N,
        ((Paper002.closedRun p q truth (sN ω) (fun j=>rN j ω) (fun j=>wN j ω) (j+1)).2.1 0-rN j ω)^2)/(N:ℝ))
        atTop (nhds (σ^2)) := by
  obtain ⟨δ,hδ,hPerf⟩:=source_uniform_canonical_nonexit_performance guo p q truth hB m k Ac Bc S W hbij
  refine ⟨δ,hδ,?_⟩
  intro Ω mΩ μ inst F s₀ hs₀ r w hr hw hS σ ν hσ hν hmean hvar hhigh href hdefined
  apply ae_all_iff.mpr
  intro N0
  let FN:=GramCov.shiftedFiltration F N0
  let sN:=fun ω=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N0
  let rN:=fun j ω=>r (N0+j) ω
  let wN:=fun j ω=>w (N0+j) ω
  have hsN:Measurable[FN 0] sN:=GramCov.Restart.source_restart_initial_adapted F p q truth s₀ hs₀ r w hr hw N0
  have hrN (j : ℕ) : Measurable[FN 0] (rN j):=by
    simpa only [FN,GramCov.shiftedFiltration,Nat.add_zero] using (hr (N0+j)).mono (F.mono (Nat.zero_le N0)) le_rfl
  have hwN (j : ℕ) : Measurable[FN (j+1)] (wN j):=by
    simpa only [FN,GramCov.shiftedFiltration,Nat.add_assoc] using hw (N0+j)
  have hSN (ω : Ω) : (sN ω).1.2.PosDef:=Paper002.closed_information_positive p q truth (s₀ ω) (hS ω) (fun j=>r j ω) (fun j=>w j ω) N0
  have hmN (j : ℕ) : μ[wN j|FN j]=ᵐ[μ]fun _=>0:=hmean (N0+j)
  have hvN (j : ℕ) : positiveConditionalMoment (FN j) μ (fun ω=>ENNReal.ofReal (wN j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2):=hvar (N0+j)
  have hhN : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (FN j) μ (fun x=>ENNReal.ofReal (|wN j x|^ν)) ω≤ENNReal.ofReal K:=by
    filter_upwards [hhigh] with ω hω
    obtain ⟨K,hK,hbound⟩:=hω
    exact ⟨K,hK,fun j=>hbound (N0+j)⟩
  have hrbN : ∀ᵐω∂μ,∃Y : ℝ,∀j,|rN j ω|≤Y:=by
    filter_upwards [href] with ω hω
    obtain ⟨Y,hY⟩:=hω
    exact ⟨Y,fun j=>hY (N0+j)⟩
  have hdN : ∀ᵐω∂μ,∀j,Paper002.closedGain p q (Paper002.closedRun p q truth (sN ω) (fun i=>rN i ω) (fun i=>wN i ω) j)≠0:=by
    filter_upwards [hdefined] with ω hω
    intro j
    change Paper002.closedGain p q (Paper002.closedRun p q truth (Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N0) (fun j=>r (N0+j) ω) (fun j=>w (N0+j) ω) j)≠0
    rw [GramCov.Restart.source_closed_run_restart]
    exact hω (N0+j)
  exact hPerf μ FN sN hsN rN wN hrN hwN hSN σ ν hσ hν hmN hvN hhN hrbN hdN

end GramCov.Nonexit
