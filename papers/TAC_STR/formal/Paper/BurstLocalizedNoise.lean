import Paper.BurstLagJoint
import LegacyPaper002.NoiseReplacement
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory ENNReal BigOperators
namespace Paper002.Moment.BurstWindow

noncomputable def futureNoiseLagGood {Ω : Type*} (w : ℕ → Ω → ℝ) (N d : ℕ)
    (v ε R : ℝ) : Set Ω:={ω | ∀ t : ℕ,
  (∑ n∈Finset.range t,w (N+n) ω^2)≤(v+ε)*(t:ℝ)+R ∧
  ∀ i j : Fin d,|((∑ n∈Finset.range t,w (N+n+i.val) ω*w (N+n+j.val) ω)-
    (if i=j then v*(t:ℝ) else 0))|≤ε*(t:ℝ)+R}

-- latex/main.tex:1004-1011, (C.3). This explicit countable event is measurable on the original noise space.
theorem future_noise_lag_good_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (w : ℕ → Ω → ℝ) (hw : ∀ n,Measurable (w n)) (N d : ℕ) (v ε R : ℝ) :
    MeasurableSet (futureNoiseLagGood w N d v ε R) := by
  simp only [futureNoiseLagGood,Set.setOf_forall,Set.setOf_and]
  apply MeasurableSet.iInter
  intro t
  apply MeasurableSet.inter
  · exact measurableSet_le (Finset.measurable_sum _ (fun n hn=>(hw (N+n)).pow_const 2)) measurable_const
  · apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    exact measurableSet_le
      (continuous_abs.measurable.comp ((Finset.measurable_sum _ (fun n hn=>
        (hw (N+n+i.val)).mul (hw (N+n+j.val)))).sub_const _)) measurable_const

-- Coupling is pathwise on the genuine original moment-localization event; it is not assumed F_N measurable.
theorem continued_noise_equal_on_localization {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (s : ℝ) (M m : ℕ) (ω : Ω) (hω : ω∈momentLocalization μ F w s m) (ξ : ℕ → ℝ) :
    (fun n=>continuedNoise μ F w s M (ENNReal.ofReal (m:ℝ)) n (ω,ξ))=(fun n=>w n ω) := by
  classical
  funext n
  unfold continuedNoise replacementNoise
  apply Set.piecewise_eq_of_mem
  exact fun j _ _=>hω j

end Paper002.Moment.BurstWindow
