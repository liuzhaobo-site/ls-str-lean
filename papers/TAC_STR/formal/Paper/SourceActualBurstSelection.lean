import LegacyPaper002.GuoBurstsFinal
import LegacyPaper002.GenuineNoise
import Paper.SourcePerformanceReduction
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter Asymptotics Paper002
open scoped ProbabilityTheory ENNReal BigOperators Topology
universe u

noncomputable def sourceBurstEligible {Ω : Type*} (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (s_init : Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ) (γ : ℝ) (n : ℕ) : Set Ω:=
  {ω| |Paper002.closedGain p q (Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) n)-truth (Fin.natAdd p 0)|≥
      |truth (Fin.natAdd p 0)|/2 ∧
    (n:ℝ)^γ≤(Paper002.closedInput p q
      (Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) n) (r n ω))^2}

-- main.tex:282-302,350-366. The actual gain/input burst test is known before the burst noise window.
theorem source_burst_eligible_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (p q : ℕ) (truth : Paper002.Vec (p+(q+1))) (s_init : Paper002.ClosedState p q)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j)) (γ : ℝ) (n : ℕ) :
    MeasurableSet[Paper002.fullReferenceFiltration r w hr hw n]
      (sourceBurstEligible p q truth s_init r w γ n) := by
  have hrun:=Paper002.closed_run_adapted p q truth s_init r w hr hw n
  have hgain:=(measurable_pi_apply (Fin.natAdd p 0)).comp hrun.fst.fst
  have hinput:=@Paper002.measurable_closed_input Ω (Paper002.fullReferenceFiltration r w hr hw n) p q
    _ _ hrun (Paper002.full_reference_measurable r w hr hw n n)
  letI : MeasurableSpace Ω:=Paper002.fullReferenceFiltration r w hr hw n
  exact (measurableSet_le measurable_const ((hgain.sub_const _).norm)).inter
    (measurableSet_le measurable_const (hinput.pow_const 2))

-- Original Guo conclusion is an explicitly accepted typed premise; all adaptation, reference/noise hypotheses and actual failure-to-selection implications are checked here.
theorem source_actual_failure_burst_selection
    (guo : Paper002.Moment.GuoGlobal.GuoRegularizedLSBounds.{u})
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s_init : Paper002.ClosedState p q) (hI : s_init.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ ν γ : ℝ) (hσ : 0<σ^2) (hν : 2<ν) (hγ : 2/ν<γ) (hγ1 : γ<1)
    (hmean : ∀n,μ[w n|Paper002.fullReferenceFiltration r w hr hw n]=ᵐ[μ]fun _=>0)
    (hvar : ∀n,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw n) μ
      (fun ω=>ENNReal.ofReal (w n ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀n,
      positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw n) μ
        (fun x=>ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀n,|r n ω|≤Y)
    (hdefined : ∀ᵐω∂μ,∀n,Paper002.closedGain p q
      (Paper002.closedRun p q truth s_init (fun j=>r j ω) (fun j=>w j ω) n)≠0) :
    ∀ᵐω∂μ,ω∈Paper002.closedFailure p q truth s_init r w→
      ∃times : ℕ→ℕ,Tendsto times atTop atTop ∧ ∀k,
        ω∈sourceBurstEligible p q truth s_init r w γ (times k) := by
  let F:=Paper002.fullReferenceFiltration r w hr hw
  have hrF (n : ℕ):=Paper002.full_reference_measurable r w hr hw n 0
  have hwF (n : ℕ):=Paper002.full_reference_innovation_measurable r w hr hw n
  have hburst:=Paper002.Moment.GuoBurstsFinal.original_bursts guo p q truth hB μ F (fun _=>s_init)
    measurable_const r w hrF hwF (fun _=>hI) σ ν γ hσ hν hγ hγ1 hmean hvar hhigh href hdefined
  have hnoise:=Paper002.Moment.GenuineNoise.genuine_noise_square_strong_law μ F w hwF σ ν hσ hν hvar hhigh
  filter_upwards [hburst,hnoise,href] with ω hb hn hrω
  intro hfail
  have hnotR : ¬(fun n=>∑j∈Finset.range n,
      (Paper002.closedResidual p q truth s_init (fun j=>r j ω) (fun j=>w j ω) j)^2)
      =o[atTop] (fun n=>(n:ℝ)):=by
    intro hR
    obtain ⟨Y,hY⟩:=hrω
    have hreg:=GramCov.source_residual_rate_regressor_bigO p q truth hB s_init
      (fun j=>r j ω) (fun j=>w j ω) Y (σ^2) hY hR hn
    exact hfail ⟨hreg,hR⟩
  have hfrequent:=hb hnotR
  obtain ⟨times,ht,hp⟩:=Filter.subseq_forall_of_frequently (x:=fun n : ℕ=>n)
    (p:=fun n=>ω∈sourceBurstEligible p q truth s_init r w γ n) tendsto_id (by simpa only [sourceBurstEligible,Set.mem_setOf_eq] using hfrequent)
  exact ⟨times,ht,hp⟩

end GramCov.GlobalActual
