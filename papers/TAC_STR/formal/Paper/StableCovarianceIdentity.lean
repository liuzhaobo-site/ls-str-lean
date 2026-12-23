import Paper.CanonicalNoise
import Paper.StableLyapunov
import Paper.StableNoise
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

-- main.tex405–407,447: the actual stationary covariance series satisfies the Lyapunov equation.
theorem impulse_covariance_lyapunov {b : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hg : ∀i,Summable (fun n : ℕ=>|((F^n)*ᵥc) i|)) :
    GramCov.CanonicalNoise.impulseCovariance (fun n : ℕ=>(F^n)*ᵥc)-
      F*GramCov.CanonicalNoise.impulseCovariance (fun n : ℕ=>(F^n)*ᵥc)*Fᵀ=vecMulVec c c := by
  rw [←GramCov.CanonicalNoise.impulse_covariance_transform _ hg F]
  ext i j
  have hh:=GramCov.CanonicalNoise.l1_coordinate_product (fun n : ℕ=>(F^n)*ᵥc) hg i j
  have he (n : ℕ) : F*ᵥ((F^n)*ᵥc)=(F^(n+1))*ᵥc := by
    rw [Matrix.mulVec_mulVec,pow_succ']
  simp only [Matrix.sub_apply,GramCov.CanonicalNoise.impulseCovariance,he,Matrix.vecMulVec_apply]
  have ht:=hh.tsum_eq_zero_add
  simp only [pow_zero,Matrix.one_mulVec] at ht
  linarith

theorem actual_covariance_lyapunov {b : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1) (variance : ℝ) :
    let Q:=variance • GramCov.CanonicalNoise.impulseCovariance (fun n : ℕ=>(F^n)*ᵥc)
    Q-F*Q*Fᵀ=variance • vecMulVec c c := by
  dsimp only
  rw [Matrix.mul_smul,Matrix.smul_mul,←smul_sub]
  rw [impulse_covariance_lyapunov F c (GramCov.stable_matrix_impulse_summable F c hF)]

-- The original covariance is now used, rather than an unspecified matrix with an extra identity premise.
theorem actual_covariance_centered_gram_identity {Ω : Type*} {b : ℕ}
    (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ))<1)
    (w : ℕ→Ω→ℝ) (variance : ℝ) (N : ℕ) (ω : Ω) :
    let Q:=variance • GramCov.CanonicalNoise.impulseCovariance (fun n : ℕ=>(F^n)*ᵥc)
    let z:=fun j=>GramCov.linearNoiseRun F c w j ω
    let Ξ:=∑j∈range N,(vecMulVec (z j) (z j)-Q)
    Ξ-F*Ξ*Fᵀ=(∑j∈range N,(
      vecMulVec (z (j+1)) (z (j+1))-F*vecMulVec (z j) (z j)*Fᵀ-
        variance • vecMulVec c c))-vecMulVec (z N) (z N) :=
  actual_centered_gram_lyapunov F c w variance _ (actual_covariance_lyapunov F c hF variance) N ω

end GramCov.StableEstimates
