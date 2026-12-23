import Paper.StableStateMoment
import Paper.StableConditionalSum
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

-- main.tex440,449: a uniform original s moment for the actual zero-state stable filter.
theorem stable_state_norm_initial_power {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (hw : ∀j,Measurable[fil (j+1)] (w j))
    (s K : ℝ) (hs : 2<s) (hK : 0≤K)
    (hhigh : ∀j,positiveConditionalMoment (fil j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]
      fun _=>ENNReal.ofReal K) :
    ∃C : ℝ,0≤C ∧ ∀n,positiveConditionalMoment (fil 0) μ
      (fun ω=>ENNReal.ofReal (‖WithLp.toLp 2 (GramCov.linearNoiseRun F c w n ω)‖^s))≤ᵐ[μ]
      fun _=>ENNReal.ofReal C := by
  let B:=∑r,∑'j : ℕ,|((F^j)*ᵥc) r|
  let A:=(b : ℝ)^(s/2-1)
  let C:=((b : ℝ)*A)*(K*B^s)
  have hA : 0≤A:=Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨C,by dsimp [C,B,A];positivity,?_⟩
  intro n
  have hz (r : Fin b) : Measurable (fun ω=>GramCov.linearNoiseRun F c w n ω r) :=
    (linear_noise_adapted fil F c w (fun j=>(hw j).stronglyMeasurable) n r).measurable.mono (fil.le n) le_rfl
  have hzm : Measurable (fun ω=>GramCov.linearNoiseRun F c w n ω) := measurable_pi_lambda _ hz
  have hnorm := euclidean_norm_measurable _ hzm
  have hsum:=positive_weighted_sum_bound (fil 0) μ (fil.le 0) univ (fun _ : Fin b=>A)
    (fun _ _=>hA) (fun r ω=>|GramCov.linearNoiseRun F c w n ω r|^s)
    (fun r=>(continuous_abs.measurable.comp (hz r)).pow_const s)
    (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _)
    (fun _=>K*B^s) (fun r _=>stable_coordinate_initial_power μ fil F c
      (GramCov.stable_matrix_impulse_summable F c hF) w hw s K (by linarith) hK hhigh n r)
  have hmono:=positive_moment_mono (fil 0) μ (fil.le 0)
    (fun ω=>ENNReal.ofReal (‖WithLp.toLp 2 (GramCov.linearNoiseRun F c w n ω)‖^s))
    (fun ω=>ENNReal.ofReal (∑r : Fin b,A*|GramCov.linearNoiseRun F c w n ω r|^s))
    (hnorm.pow_const s).ennreal_ofReal
    ((Finset.measurable_sum _ (fun r _=>measurable_const.mul
      ((continuous_abs.measurable.comp (hz r)).pow_const s))).ennreal_ofReal)
    (ae_of_all μ (fun ω=>ENNReal.ofReal_le_ofReal (by
      rw [←Finset.mul_sum]
      exact euclidean_power_coordinate_bound _ s hs)))
  exact hmono.trans (by simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,C] using hsum)

end GramCov.StableEstimates
