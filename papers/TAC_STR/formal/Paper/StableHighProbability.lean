import Paper.StableSimultaneous
import Paper.StableProbabilityThreshold
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

-- main.tex438–441: any prescribed high conditional probability, with one actual all-time event.
theorem stable_actual_high_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (fil : Filtration ℕ mΩ)
    {b d : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (v : ℕ→Ω→GramCov.RLS.Vec d)
    (hw : ∀j,Measurable[fil (j+1)] (w j))
    (hv : ∀j i,StronglyMeasurable[fil 0] (fun ω=>v j ω i))
    (p K variance Y η : ℝ) (hp : 1<p) (hp2 : p≤2) (hK : 0≤K)
    (hvariance : 0<variance) (hη : 0<η) (hY : ∀j ω,‖WithLp.toLp 2 (v j ω)‖≤Y)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (hhigh : ∀j,positiveConditionalMoment (fil j) μ (fun ω=>ENNReal.ofReal (|w j ω|^(2*p)))≤ᵐ[μ]
      fun _=>ENNReal.ofReal K)
    (hQ : (variance • GramCov.CanonicalNoise.impulseCovariance (fun n : ℕ=>(F^n)*ᵥc)).PosDef) :
    ∃cG Cnoise : ℝ,0<cG ∧ 0<Cnoise ∧ ∀α : ℝ,0<α→
      ∃R : ℝ,1≤R ∧ ∃G : Set Ω,MeasurableSet G ∧
        ((fun _=>1-α)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|fil 0]) ∧
        ∀ω∈G,∀n : ℕ,
          ‖matrixEuclidean (∑j∈range n,vecMulVec (GramCov.linearNoiseRun F c w j ω) (v j ω))‖≤η*n+R ∧
          (∀x : GramCov.RLS.Vec b,cG*(n-R)*‖WithLp.toLp 2 x‖^2≤
            x⬝ᵥ((∑j∈range n,vecMulVec (GramCov.linearNoiseRun F c w j ω)
              (GramCov.linearNoiseRun F c w j ω))*ᵥx)) ∧
          (∑j∈range n,w j ω^2)≤Cnoise*(n+R) := by
  obtain ⟨cG,Cnoise,Ccross,Ctail,hcG,hCnoise,hCcross,hCtail,ht⟩:=
    stable_actual_simultaneous_bounds μ fil F c hF w v hw hv p K variance Y η hp hp2 hK
      hvariance hη hY hmean hvar hhigh hQ
  refine ⟨cG,Cnoise,hcG,hCnoise,?_⟩
  intro α hα
  obtain ⟨R,hR,hsmall⟩:=simultaneous_tail_probability_threshold p Ccross Ctail α hp hα
  obtain ⟨G,hG,hP,hgood⟩:=ht R hR
  refine ⟨R,hR,G,hG,?_ ,hgood⟩
  filter_upwards [hP] with ω hP
  linarith

end GramCov.StableEstimates
