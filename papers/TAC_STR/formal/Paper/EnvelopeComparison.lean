import Paper.SourceCoordinateNoise
import Paper.SourceUpdateEnergy

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem shifted_noise_envelope_identity (ρ : ℝ) (w : ℕ→ℝ) (N : ℕ) :
    GramCov.FrozenDerivative.noiseEnvelope ρ (fun i=>w (i-1)) N=
      ∑j∈Finset.range N,ρ^(N-(j+1))*|w j| := by
  simp only [GramCov.FrozenDerivative.noiseEnvelope, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show N-1-j=N-(j+1) by omega]

theorem finite_noise_envelope_square_monotone (ρ σ : ℝ) (hρ : 0≤ρ) (hρσ : ρ≤σ)
    (w : ℕ→ℝ) (N : ℕ) :
    (∑j∈Finset.range N,ρ^(N-(j+1))*|w j|)^2≤
      (∑j∈Finset.range N,σ^(N-(j+1))*|w j|)^2 := by
  have h:=finite_noise_envelope_monotone ρ σ hρ hρσ w N
  have hn : 0≤∑j∈Finset.range N,ρ^(N-(j+1))*|w j| :=
    Finset.sum_nonneg (fun j hj=>mul_nonneg (pow_nonneg hρ _) (abs_nonneg _))
  nlinarith

end GramCov.LocalEnergy
