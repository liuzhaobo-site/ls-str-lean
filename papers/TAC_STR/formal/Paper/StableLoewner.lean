import Paper.StableImpulseNorm
set_option autoImplicit false
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

-- main.tex412–418: same source SF strengthens the older coordinate bound; singular G remains allowed.
theorem stable_cross_loewner_exact_impulse {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b d : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (variance : ℝ) (hv0 : 0<variance)
    (hw : ∀j,StronglyMeasurable[fil (j+1)] (w j))
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (N : ℕ) (v : Fin N→Ω→GramCov.RLS.Vec d)
    (hv : ∀j i,StronglyMeasurable[fil 0] (fun ω=>v j ω i))
    (hvb : ∀j i,∃K,∀ω,‖v j ω i‖≤K) :
    let C:=fun ω=>GramCov.referenceCross (fun j=>GramCov.linearNoiseRun F c w j.val ω) (fun j=>v j ω)
    let G:=fun ω=>GramCov.referenceGram (fun j=>v j ω)
    let SF:=∑'a : ℕ,‖WithLp.toLp 2 ((F^a)*ᵥc)‖
    ∀ᵐω∂μ,∀x : GramCov.RLS.Vec d,
      x⬝ᵥ(GramCov.conditionalMatrix (fil 0) μ (fun ω=>(C ω)ᵀ*C ω) ω*ᵥx)≤
        (variance*SF^2)*(x⬝ᵥ(G ω*ᵥx)) := by
  dsimp only
  have hb:=(GramCov.stable_noise_covariance_bounds μ fil w variance hv0 hw hmean hvar F c hF N v hv hvb).1
  have hκ:=coordinate_l1_square_le_impulse_l2_square (fun a=>(F^a)*ᵥc)
    (stable_euclidean_impulse_summable F c hF)
  filter_upwards [hb] with ω hb x
  refine (hb x).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ hv0.le)
    ((GramCov.reference_gram_positive (fun j=>v j ω)).2 x)

end GramCov.StableEstimates
