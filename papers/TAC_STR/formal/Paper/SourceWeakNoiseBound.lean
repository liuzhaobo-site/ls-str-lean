import Paper.FrozenWeakNoise

set_option autoImplicit false
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking

theorem source_frozen_weak_noise_bound (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (V : GramCov.RLS.Mat m) :
    ∃δ C ρ : ℝ,0<δ ∧ 0≤C ∧ 0<ρ ∧ ρ<1 ∧ ∀e : Coordinates m (k+1),‖e‖≤δ→
      ∀(truth : Vec (p+(q+1))) (w : ℕ→ℝ),
      1-Paper002.Moment.BurstWindow.impulseOutputPolynomial p q truth=1+D*Ac→
      Paper002.Moment.BurstWindow.impulseInputPolynomial p q truth=D*Bc→
      let θ:=perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S V e)
      θ (Fin.natAdd p 0)≠0→∀N : ℕ,
      |PowerSeries.coeff N ((Bc : PowerSeries ℝ)*PowerSeries.mk (fun j : ℕ=>fixedInputSignal p q truth θ 0 w (j:ℤ))-
        (Ac : PowerSeries ℝ)*PowerSeries.mk (fun j : ℕ=>fixedOutputSignal p q truth θ 0 w (j:ℤ)))|≤
        C*‖e.1‖*(∑j∈Finset.range N,ρ^(N-(j+1))*|w j|) := by
  obtain ⟨δ,C,ρ,hδ,hC,hρ,hρ1,hg⟩:=actual_weak_coefficient_amplitude p (q+1) m k D Ac Bc
    hAc hA hB hsize hTrueA hTrueB hmin S hS V
  refine ⟨δ,C,ρ,hδ,hC,hρ,hρ1,?_⟩
  intro e he truth w hmodelA hmodelB
  dsimp only
  intro hgain N
  rw [actual_frozen_weak_noise_series p q m k truth D Ac Bc hmodelA hmodelB S V e w hgain]
  exact causal_noise_coefficient_bound (fun j=>actualWeakCoefficient p (q+1) m k D Ac Bc S V j e)
    w ρ C ‖e.1‖ hρ hρ1.le hC (norm_nonneg _) (actual_weak_noise_current_coefficient p (q+1) m k D Ac Bc hAc S V e)
    (hg e he) N

end GramCov.LocalEnergy
