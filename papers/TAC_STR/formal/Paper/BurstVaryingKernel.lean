import Paper.BurstVaryingSignals
import Paper.BurstPlantProjection
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Real Matrix Polynomial Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.FrozenTracking
open GramCov.SourceWeak GramCov.RecordMeasure Paper002.Moment.BurstWindow

-- latex/main.tex:291-296,1009-1016. The retained stable state depends only on the actual past.
theorem polynomial_filter_negative_congr (P : ℝ[X]) (f g : Signal)
    (hfg : ∀ t : ℤ,t<0 → f t=g t) (t : ℤ) (ht : t<0) :
    polynomialFilter P f t=polynomialFilter P g t := by
  rw [polynomial_filter_coefficients,polynomial_filter_coefficients]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hfg (t-(j:ℤ)) (by omega)]

theorem plant_kernel_initial_state_congr (p q a : ℕ) (truth : Vec (p+(q+1)))
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (Y₁ U₁ Y₂ U₂ : Signal) (w₁ w₂ : ℕ → ℝ)
    (hY : ∀ t : ℤ,t<0 → Y₁ t=Y₂ t) (hU : ∀ t : ℤ,t<0 → U₁ t=U₂ t) :
    plantKernelBoundaryState p q a truth V Y₁ U₁ w₁ 0=
      plantKernelBoundaryState p q a truth V Y₂ U₂ w₂ 0 := by
  funext j
  rcases j with ⟨i,j⟩
  cases j with
  | inl j =>
    dsimp only [plantKernelBoundaryState,boundaryState,physicalPlantResidual,Pi.add_apply,Pi.sub_apply]
    rw [polynomial_filter_negative_congr _ _ _ hY _ (by omega),
      polynomial_filter_negative_congr _ _ _ hU _ (by omega)]
    ring
  | inr j =>
    dsimp only [plantKernelBoundaryState,boundaryState,physicalKernelResponse,Pi.add_apply]
    rw [polynomial_filter_negative_congr _ _ _ hY _ (by omega),
      polynomial_filter_negative_congr _ _ _ hU _ (by omega)]

-- This is the kernel part of (C.4) along the same arbitrary realized auxiliary coefficients.
theorem varying_kernel_homogeneous_energy (p q m : ℕ) (e : Fin m ≃ Fin (p+(q+1)))
    (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ) :
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∃ C : ℝ,0<C ∧ ∀ (θ : ℕ → Vec (p+(q+1))) (s₀ : ClosedState p q)
      (r w : ℕ → ℝ) (T : ℕ),
      (∑ j∈Finset.range T,‖WithLp.toLp 2 ((1-P)*ᵥ(Γᵀ*ᵥfinitePhi p q (θ j)
        (historyRun p q truth θ (closedHistory p q s₀) 0 0 j) 0))‖^2)≤
        C*‖WithLp.toLp 2 (plantKernelBoundaryState p q m truth (Γ*(1-P))
          (varyingOutputSignal p q truth θ s₀ r w) (varyingInputSignal p q truth θ s₀ r w) w 0)‖^2 := by
  dsimp only
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  obtain ⟨C,hC,he⟩:=plant_projected_kernel_homogeneous_energy p q m e truth hmin Γ
  refine ⟨C,hC,?_⟩
  intro θ s₀ r w T
  have hh:=he (varyingOutputSignal p q truth θ s₀ 0 0) (varyingInputSignal p q truth θ s₀ 0 0) 0
    (varying_signal_plant_equation p q truth θ s₀ 0 0) 0 (fun _=>rfl)
  have hY : ∀ t : ℤ,t<0 → varyingOutputSignal p q truth θ s₀ 0 0 t=
      varyingOutputSignal p q truth θ s₀ r w t := by
    intro t ht
    cases t with
    | ofNat n => change (n:ℤ)<0 at ht;omega
    | negSucc n => rfl
  have hU : ∀ t : ℤ,t<0 → varyingInputSignal p q truth θ s₀ 0 0 t=
      varyingInputSignal p q truth θ s₀ r w t := by
    intro t ht
    cases t with
    | ofNat n => change (n:ℤ)<0 at ht;omega
    | negSucc n => rfl
  have hinit:=plant_kernel_initial_state_congr p q m truth (Γ*(1-P)) _ _ _ _ 0 w hY hU
  rw [hinit] at hh
  have hpartial:=(hh.1.sum_le_tsum (Finset.range T) (fun n hn=>sq_nonneg _)).trans hh.2
  simpa only [zero_add,varying_regressor_signal_coordinates,Pi.zero_apply] using hpartial

end GramCov.FrozenTracking
