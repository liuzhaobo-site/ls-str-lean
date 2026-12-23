import Paper.StableLocalization
set_option autoImplicit false
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

theorem actual_cross_norm_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {b d : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (w : ℕ→Ω→ℝ) (v : ℕ→Ω→GramCov.RLS.Vec d)
    (hw : ∀j,StronglyMeasurable (w j)) (hv : ∀j i,StronglyMeasurable (fun ω=>v j ω i)) (t : ℕ) :
    Measurable (fun ω=>‖matrixEuclidean
      (∑j∈range t,vecMulVec (GramCov.linearNoiseRun F c w j ω) (v j ω))‖) := by
  apply Measurable.norm
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_lambda
  intro ij
  simpa only [matrixEuclidean,Matrix.sum_apply,Matrix.vecMulVec_apply] using
    Finset.measurable_sum (range t) (fun j _=>
      (GramCov.initial_reference_response_measurable mΩ F c w hw j ij.1).measurable.mul (hv j ij.2).measurable)

-- main.tex419–424: the genuine stable cross process has a linear maximal second-moment budget.
theorem bounded_reference_cross_linear_maximal_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b d : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (v : ℕ→Ω→GramCov.RLS.Vec d) (variance Y : ℝ)
    (hv0 : 0≤variance) (hw : ∀j,StronglyMeasurable[fil (j+1)] (w j))
    (hL2 : ∀j,MemLp (w j) 2 μ)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (hv : ∀j i,StronglyMeasurable[fil 0] (fun ω=>v j ω i))
    (hY : ∀j ω,‖WithLp.toLp 2 (v j ω)‖≤Y) :
    let X:=fun t ω=>‖matrixEuclidean (∑j∈range t,vecMulVec (GramCov.linearNoiseRun F c w j ω) (v j ω))‖
    let K:=4*variance*(∑'a : ℕ,‖WithLp.toLp 2 ((F^a)*ᵥc)‖)^2*Y^2
    ∀N,positiveConditionalMoment (fil 0) μ
      (fun ω=>ENNReal.ofReal ((Doob.runMax X N ω)^2))≤ᵐ[μ]fun _=>ENNReal.ofReal (K*N) := by
  dsimp only
  intro N
  have hb:=stable_cross_maximal_square_finite_reference μ fil F c hF w v variance hv0 hw hL2 hmean hvar hv N
  have he (j : ℕ) (ω : Ω) : (∑i,v j ω i^2)≤Y^2 := by
    have hh:=pow_le_pow_left₀ (norm_nonneg _) (hY j ω) 2
    simpa only [EuclideanSpace.norm_sq_eq,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs] using hh
  filter_upwards [hb] with ω hb
  apply hb.trans
  apply ENNReal.ofReal_le_ofReal
  have hh:=(Finset.sum_le_sum (s:=range N) (fun j _=>he j ω))
  simp only [sum_const,card_range,nsmul_eq_mul] at hh
  have hh':=mul_le_mul_of_nonneg_left hh
    (by positivity : 0≤4*variance*(∑'a : ℕ,‖WithLp.toLp 2 ((F^a)*ᵥc)‖)^2)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hh'

end GramCov.StableEstimates
