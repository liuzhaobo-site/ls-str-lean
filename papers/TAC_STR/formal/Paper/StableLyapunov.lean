import Paper.NoiseRecursion
import Mathlib.Tactic.Abel

set_option autoImplicit false
open Matrix Finset
open scoped BigOperators
namespace GramCov.StableEstimates

-- main.tex446–450: the true cumulative state Gram, including its terminal state.
theorem centered_gram_lyapunov_identity {b : ℕ} (F : GramCov.RLS.Mat b)
    (Z : ℕ→GramCov.RLS.Mat b) (hZ : Z 0=0) (Ω : GramCov.RLS.Mat b) (N : ℕ) :
    (∑j∈range N,(Z j-Ω))-F*(∑j∈range N,(Z j-Ω))*Fᵀ=
      (∑j∈range N,(Z (j+1)-F*Z j*Fᵀ-(Ω-F*Ω*Fᵀ)))-Z N := by
  induction N with
  | zero => simp [hZ]
  | succ N ih =>
    simp only [sum_range_succ,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul]
    rw [show (∑j∈range N,(Z j-Ω))+(Z N-Ω)-
      (F*(∑j∈range N,(Z j-Ω))*Fᵀ+(F*Z N*Fᵀ-F*Ω*Fᵀ))=
      ((∑j∈range N,(Z j-Ω))-F*(∑j∈range N,(Z j-Ω))*Fᵀ)+
        (Z N-Ω-F*Z N*Fᵀ+F*Ω*Fᵀ) by abel]
    rw [ih]
    abel

theorem actual_centered_gram_lyapunov {Ω : Type*} {b : ℕ}
    (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b) (w : ℕ→Ω→ℝ)
    (v : ℝ) (Q : GramCov.RLS.Mat b)
    (hQ : Q-F*Q*Fᵀ=v • vecMulVec c c) (N : ℕ) (ω : Ω) :
    let z:=fun j=>GramCov.linearNoiseRun F c w j ω
    let Ξ:=∑j∈range N,(vecMulVec (z j) (z j)-Q)
    Ξ-F*Ξ*Fᵀ=(∑j∈range N,(
      vecMulVec (z (j+1)) (z (j+1))-F*vecMulVec (z j) (z j)*Fᵀ-
        v • vecMulVec c c))-vecMulVec (z N) (z N) := by
  dsimp only
  have hz : vecMulVec (GramCov.linearNoiseRun F c w 0 ω)
      (GramCov.linearNoiseRun F c w 0 ω)=0 := by
    ext r s
    simp [GramCov.linearNoiseRun,Matrix.vecMulVec_apply]
  simpa only [hQ] using centered_gram_lyapunov_identity F
    (fun j=>vecMulVec (GramCov.linearNoiseRun F c w j ω) (GramCov.linearNoiseRun F c w j ω)) hz Q N

end GramCov.StableEstimates
