import Paper.StableCovarianceVersion
import Paper.StableHighProbability
import Paper.StableCrossRate
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

-- main.tex405–452: all clauses of original A.2 for the actual system, including finite random references.
-- Conditional covariance is its nonnegative quadratic-form version, so no global reference integrability is added.
theorem source_stable_system_estimates {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (fil : Filtration ℕ mΩ)
    {b d : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (v : ℕ→Ω→GramCov.RLS.Vec d)
    (hw : ∀j,Measurable[fil (j+1)] (w j))
    (hv : ∀j i,StronglyMeasurable[fil 0] (fun ω=>v j ω i))
    (s K variance : ℝ) (hs : 2<s) (hs3 : s<3) (hK : 0≤K) (hvariance : 0<variance)
    (hmean : ∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>w j ω*w j ω)|fil j]=ᵐ[μ]fun _=>variance)
    (hhigh : ∀j,positiveConditionalMoment (fil j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]
      fun _=>ENNReal.ofReal K)
    (hQ : (variance • GramCov.CanonicalNoise.impulseCovariance (fun n : ℕ=>(F^n)*ᵥc)).PosDef) :
    let Q:=variance • GramCov.CanonicalNoise.impulseCovariance (fun n : ℕ=>(F^n)*ᵥc)
    let z:=fun n ω=>GramCov.linearNoiseRun F c w n ω
    let C:=fun n ω=>∑j∈range n,vecMulVec (z j ω) (v j ω)
    let G:=fun n ω=>∑j∈range n,vecMulVec (v j ω) (v j ω)
    let SF:=∑'a : ℕ,‖WithLp.toLp 2 ((F^a)*ᵥc)‖
    Summable (fun a : ℕ=>‖WithLp.toLp 2 ((F^a)*ᵥc)‖) ∧
    (∀N : ℕ,∃M : Ω→GramCov.RLS.Mat d,
      (∀i j,Measurable[fil 0] (fun ω=>M ω i j)) ∧ (∀ω,(M ω).IsSymm) ∧
      (∀x : GramCov.RLS.Vec d,positiveConditionalMoment (fil 0) μ
        (fun ω=>ENNReal.ofReal (‖WithLp.toLp 2 (C N ω*ᵥx)‖^2))=ᵐ[μ]
        fun ω=>ENNReal.ofReal (x⬝ᵥ(M ω*ᵥx))) ∧
      (∀ᵐω∂μ,∀x : GramCov.RLS.Vec d,0≤x⬝ᵥ(M ω*ᵥx) ∧
        x⬝ᵥ(M ω*ᵥx)≤(variance*SF^2)*(x⬝ᵥ(G N ω*ᵥx))) ∧
      (positiveConditionalMoment (fil 0) μ
        (fun ω=>ENNReal.ofReal ((Doob.runMax (fun t ω=>‖matrixEuclidean (C t ω)‖) N ω)^2))≤ᵐ[μ]
        fun ω=>ENNReal.ofReal (4*variance*SF^2*∑j∈range N,∑i,v j ω i^2))) ∧
    (∀ε : ℝ,0<ε→∃Ct : ℝ,0≤Ct ∧ ∀R : ℝ,1≤R→
      μ[({ω | ∃n : ℕ,ε*(R+n)< ‖matrixEuclidean (∑j∈range n,(vecMulVec (z j ω) (z j ω)-Q))‖}).indicator
        (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>Ct*R^(1-s/2)) ∧
    (∀Y : ℝ,(∀j ω,‖WithLp.toLp 2 (v j ω)‖≤Y)→
      (∀η : ℝ,0<η→∀R : ℝ,1≤R→
        μ[({ω | ∃n : ℕ,η*n+R< ‖matrixEuclidean (C n ω)‖}).indicator (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]
          fun _=>((2+4/η^2)*(4*variance*SF^2*Y^2))/R) ∧
      (∀a : ℝ,0<a→∀ᵐω∂μ,(fun N=>Doob.runMax (fun t (_ : Unit)=>‖matrixEuclidean (C t ω)‖) N ())=O[atTop]
        (fun N : ℕ=>(N:ℝ)^(1/2+a))) ∧
      (∀η : ℝ,0<η→∃cG Cnoise : ℝ,0<cG ∧ 0<Cnoise ∧ ∀α : ℝ,0<α→
        ∃R : ℝ,1≤R ∧ ∃E : Set Ω,MeasurableSet E ∧
          ((fun _=>1-α)≤ᵐ[μ]μ[E.indicator (fun _=>(1:ℝ))|fil 0]) ∧
          ∀ω∈E,∀n : ℕ,‖matrixEuclidean (C n ω)‖≤η*n+R ∧
            (∀x : GramCov.RLS.Vec b,cG*(n-R)*‖WithLp.toLp 2 x‖^2≤
              x⬝ᵥ((∑j∈range n,vecMulVec (z j ω) (z j ω))*ᵥx)) ∧
            (∑j∈range n,w j ω^2)≤Cnoise*(n+R))) := by
  dsimp only
  have hwL2 (j : ℕ) : MemLp (w j) 2 μ:=
    (memLp_of_positive_power_bound (fil j) μ (fil.le j) (w j)
      ((hw j).mono (fil.le (j+1)) le_rfl) s K (by linarith) (hhigh j)).mono_exponent (by
      simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hs.le)
  have hp : 1<s/2:=by linarith
  have hp2 : s/2≤2:=by linarith
  have hhighp : ∀j,positiveConditionalMoment (fil j) μ
      (fun ω=>ENNReal.ofReal (|w j ω|^(2*(s/2))))≤ᵐ[μ]fun _=>ENNReal.ofReal K := by
    simpa only [show 2*(s/2)=s by ring] using hhigh
  refine ⟨stable_euclidean_impulse_summable F c hF,?_ ,?_ ,?_⟩
  · intro N
    obtain ⟨M,hMm,hMsym,hrepr,hbound⟩:=stable_cross_covariance_finite_version μ fil F c hF w variance hvariance
      (fun j=>(hw j).stronglyMeasurable) hwL2 hmean hvar N (fun j=>v j.val) (fun j i=>hv j.val i)
    have hc (ω : Ω) : GramCov.referenceCross (fun j : Fin N=>GramCov.linearNoiseRun F c w j.val ω)
        (fun j=>v j.val ω)=∑j∈range N,vecMulVec (GramCov.linearNoiseRun F c w j ω) (v j ω) := by
      rw [GramCov.referenceCross,Fin.sum_univ_eq_sum_range (fun j : ℕ=>vecMulVec
        (GramCov.linearNoiseRun F c w j ω) (v j ω)) N]
    have hg (ω : Ω) : GramCov.referenceGram (fun j : Fin N=>v j.val ω)=∑j∈range N,vecMulVec (v j ω) (v j ω) := by
      rw [GramCov.referenceGram,Fin.sum_univ_eq_sum_range (fun j : ℕ=>vecMulVec (v j ω) (v j ω)) N]
    refine ⟨M,hMm,hMsym,?_ ,?_ ,?_⟩
    · intro x
      simpa only [hc] using hrepr x
    · simpa only [hg] using hbound
    · exact stable_cross_maximal_square_finite_reference μ fil F c hF w v variance hvariance.le
        (fun j=>(hw j).stronglyMeasurable) hwL2 hmean hvar hv N
  · intro ε hε
    exact stable_actual_centered_gram_tail μ fil F c hF w hw (s/2) K variance ε hp hp2 hK hε hmean hvar hhighp
  · intro Y hY
    refine ⟨?_ ,?_ ,?_⟩
    · intro η hη R hR
      exact stable_cross_linear_crossing μ fil F c hF w v variance Y η hvariance.le hη
        (fun j=>(hw j).stronglyMeasurable) hwL2 hmean hvar hv hY R hR
    · intro a ha
      exact stable_cross_almost_sure_bigO μ fil F c hF w v variance Y a hvariance.le ha
        (fun j=>(hw j).stronglyMeasurable) hwL2 hmean hvar hv hY
    · intro η hη
      exact stable_actual_high_probability μ fil F c hF w v hw hv (s/2) K variance Y η hp hp2 hK
        hvariance hη hY hmean hvar hhighp hQ

end GramCov.StableEstimates
