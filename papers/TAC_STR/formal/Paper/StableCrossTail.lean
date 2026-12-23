import Paper.StableCrossMoment
import Paper.StableDyadicCrossing
set_option autoImplicit false
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

-- main.tex419–423: actual stable convolution, arbitrary initially-known bounded reference, all-time conditional1/R bound.
theorem stable_cross_linear_crossing {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b d : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (v : ℕ→Ω→GramCov.RLS.Vec d) (variance Y η : ℝ)
    (hv0 : 0≤variance) (hη : 0<η) (hw : ∀j,StronglyMeasurable[fil (j+1)] (w j))
    (hL2 : ∀j,MemLp (w j) 2 μ)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (hv : ∀j i,StronglyMeasurable[fil 0] (fun ω=>v j ω i))
    (hY : ∀j ω,‖WithLp.toLp 2 (v j ω)‖≤Y) (R : ℝ) (hR : 1≤R) :
    let X:=fun t ω=>‖matrixEuclidean (∑j∈range t,vecMulVec (GramCov.linearNoiseRun F c w j ω) (v j ω))‖
    let K:=4*variance*(∑'a : ℕ,‖WithLp.toLp 2 ((F^a)*ᵥc)‖)^2*Y^2
    μ[({ω|∃t : ℕ,η*t+R<X t ω}).indicator (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]
      fun _=>((2+4/η^2)*K)/R := by
  dsimp only
  apply conditional_linear_crossing_of_maximal_square (fil 0) μ (fil.le 0) _
    (fun t=>actual_cross_norm_measurable F c w v
      (fun j=>(hw j).mono (fil.le (j+1))) (fun j i=>(hv j i).mono (fil.le 0)) t)
    _ η (by positivity) hη
    (bounded_reference_cross_linear_maximal_moment μ fil F c hF w v variance Y hv0 hw hL2 hmean hvar hv hY)
    R hR

end GramCov.StableEstimates
