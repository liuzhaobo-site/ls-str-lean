import Paper.SourceKnownLocalization
import Paper.SourceContinuedNoiseData
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter Set Paper002
open scoped ProbabilityTheory ENNReal Topology

noncomputable def sourcePrefixKeep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ→Ω→ℝ)
    (s : ℝ) (b N : ℕ) : Set Ω:=
    {ω | ∀j<N,positiveConditionalMoment (F j) μ (fun x=>ENNReal.ofReal (|w j x|^s)) ω≤ENNReal.ofReal (b:ℝ)}

-- The finite original prefix is genuinely known at its endpoint, although the complete moment stratum is only F_infinity measurable.
theorem source_prefix_keep_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ→Ω→ℝ)
    (s : ℝ) (b N : ℕ) : MeasurableSet[F N] (sourcePrefixKeep μ F w s b N) := by
  simp only [sourcePrefixKeep,Set.setOf_forall]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro hj
  exact measurableSet_le ((positive_moment_measurable (F j) μ _).mono (F.mono hj.le) le_rfl) measurable_const

-- With replacement starting at zero, this exact prefix test preserves every original innovation used in the actual state at N.
theorem source_prefix_keep_noise_coupling {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ→Ω→ℝ)
    (s : ℝ) (b N : ℕ) (ω : Ω) (hω : ω∈sourcePrefixKeep μ F w s b N) (ξ : ℕ→ℝ) :
    ∀j<N,continuedNoise μ F w s 0 (ENNReal.ofReal (b:ℝ)) j (ω,ξ)=w j ω := by
  classical
  intro j hj
  unfold continuedNoise replacementNoise
  apply Set.piecewise_eq_of_mem
  exact fun k _ hkj=>hω k (lt_of_le_of_lt hkj hj)

theorem source_prefix_keep_closed_run_coupling {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ→Ω→ℝ)
    (s : ℝ) (b N : ℕ) (ω : Ω) (hω : ω∈sourcePrefixKeep μ F w s b N) (ξ : ℕ→ℝ)
    (p q : ℕ) (truth : Paper002.Vec (p+(q+1))) (s_init : Paper002.ClosedState p q) (r : ℕ→ℝ) :
    Paper002.closedRun p q truth s_init r (fun j=>continuedNoise μ F w s 0 (ENNReal.ofReal (b:ℝ)) j (ω,ξ)) N=
      Paper002.closedRun p q truth s_init r (fun j=>w j ω) N := by
  apply Paper002.closed_run_prefix
  · exact fun _ _=>rfl
  · exact source_prefix_keep_noise_coupling μ F w s b N ω hω ξ

-- All original reference values are F_0-known, so their localization is a finite-time known event as well.
theorem source_reference_cell_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j)) (a n : ℕ) :
    MeasurableSet[Paper002.fullReferenceFiltration r w hr hw n] {ω | ∀j,|r j ω|≤(a:ℝ)} := by
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter (fun j=>measurableSet_le
    (continuous_abs.measurable.comp (Paper002.full_reference_measurable r w hr hw j n)) measurable_const)
end GramCov.GlobalActual
