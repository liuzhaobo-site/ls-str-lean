import Paper.StableStateNormMoment
import Paper.StablePointwiseTail
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

theorem stable_state_square_linear_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (hw : ∀j,Measurable[fil (j+1)] (w j))
    (p K ε : ℝ) (hp : 1<p) (hK : 0≤K) (hε : 0<ε)
    (hhigh : ∀j,positiveConditionalMoment (fil j) μ (fun ω=>ENNReal.ofReal (|w j ω|^(2*p)))≤ᵐ[μ]
      fun _=>ENNReal.ofReal K) :
    ∃C : ℝ,0≤C ∧ ∀R : ℝ,1≤R→
      μ[({ω | ∃n : ℕ,ε*(R+n)< ‖WithLp.toLp 2 (GramCov.linearNoiseRun F c w n ω)‖^2}).indicator
        (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>C*R^(1-p) := by
  obtain ⟨C,hC,hbound⟩:=stable_state_norm_initial_power μ fil F c hF w hw (2*p) K (by linarith) hK hhigh
  let f:=fun n ω=>‖WithLp.toLp 2 (GramCov.linearNoiseRun F c w n ω)‖^2
  have hf (n : ℕ) : Measurable (f n) := by
    have hm:=euclidean_norm_measurable (fun ω=>GramCov.linearNoiseRun F c w n ω)
      (measurable_pi_lambda _ (fun i=>(linear_noise_adapted fil F c w
        (fun j=>(hw j).stronglyMeasurable) n i).measurable.mono (fil.le n) le_rfl))
    exact hm.pow_const 2
  have hfb (n : ℕ) : positiveConditionalMoment (fil 0) μ
      (fun ω=>ENNReal.ofReal (|f n ω|^p))≤ᵐ[μ]fun _=>ENNReal.ofReal C := by
    have he (ω : Ω) : |f n ω|^p=‖WithLp.toLp 2 (GramCov.linearNoiseRun F c w n ω)‖^(2*p) := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (Real.rpow_natCast_mul (norm_nonneg _) 2 p).symm
    simpa only [he] using hbound n
  have hpm : 0<p-1:=by linarith
  refine ⟨C*ε^(-p)*(1+1/(p-1)),by positivity,?_⟩
  intro R hR
  have hh:=initial_power_linear_crossing (fil 0) μ (fil.le 0) f hf p C ε hp hC hε hfb R hR
  simpa only [f,abs_pow,abs_norm] using hh

end GramCov.StableEstimates
