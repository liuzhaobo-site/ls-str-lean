import Paper.BurstVaryingEnergy
import Paper.BurstVaryingKernel
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Real Matrix Polynomial Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FrozenTracking
open GramCov.GrowthState GramCov.SourceWeak Paper002.Moment.BurstWindow

-- latex/main.tex:1009-1016, all three energies in (C.4), with the same actual Γ and retained kernel state.
theorem source_varying_transition_energies (p q m : ℕ) (e : Fin m ≃ Fin (p+(q+1)))
    (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ) :
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ (θ : ℕ → Vec (p+(q+1))) (s₀ : ClosedState p q)
      (r w : ℕ → ℝ) (T : ℕ),
      (∀ j<T,θ j (Fin.natAdd p 0)≠0) →
      (∀ j<T,‖WithLp.toLp 2 (θ j-truth)‖≤δ) →
      let h:=fun j=>Γᵀ*ᵥfinitePhi p q (θ j) (historyRun p q truth θ (closedHistory p q s₀) 0 0 j) 0
      let f:=fun j=>Γᵀ*ᵥfinitePhi p q (θ j) (historyRun p q truth θ 0 r w j) (r j)
      (∀ j : ℕ,Γᵀ*ᵥfinitePhi p q (θ j)
        (historyRun p q truth θ (closedHistory p q s₀) r w j) (r j)=h j+f j) ∧
      (∑ j∈Finset.range T,‖WithLp.toLp 2 (h j)‖^2)≤C*GuoBursts.physicalHistorySquare p q s₀ ∧
      (∑ j∈Finset.range T,‖WithLp.toLp 2 ((1-P)*ᵥh j)‖^2)≤
        C*‖WithLp.toLp 2 (plantKernelBoundaryState p q m truth (Γ*(1-P))
          (varyingOutputSignal p q truth θ s₀ r w) (varyingInputSignal p q truth θ s₀ r w) w 0)‖^2 ∧
      (∑ j∈Finset.range T,‖WithLp.toLp 2 (f j)‖^2)≤C*∑ j∈Finset.range T,((r j)^2+(w j)^2) := by
  dsimp only
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  have hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0 := by
    intro z hz
    simpa only [Polynomial.eval_map,Polynomial.aeval_def,trueInputCoefficients,input_polynomial_ofFn] using hB z hz
  obtain ⟨δ,C₁,hδ,hC₁,he⟩:=varying_transformed_homogeneous_forced_energy p q m truth hB Γ
  obtain ⟨C₂,hC₂,hk⟩:=varying_kernel_homogeneous_energy p q m e truth hmin Γ
  let C:=max C₁ C₂
  have hC : 0<C := hC₁.trans_le (le_max_left _ _)
  refine ⟨δ,C,hδ,hC,?_⟩
  intro θ s₀ r w T hgain hclose
  have hh:=he θ s₀ r w T hgain hclose
  refine ⟨?_,hh.1.trans ?_,(hk θ s₀ r w T).trans ?_,hh.2.trans ?_⟩
  · intro j
    rw [regressor_run_homogeneous_decomposition,Matrix.mulVec_add]
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (GuoBursts.physical_history_square_nonneg p q s₀)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg (fun j _=>add_nonneg (sq_nonneg _) (sq_nonneg _)))

end GramCov.FrozenTracking
