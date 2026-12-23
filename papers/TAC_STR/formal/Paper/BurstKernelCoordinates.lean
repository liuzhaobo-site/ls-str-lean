import Paper.BurstBasicJoint
import Paper.BurstKernelRecurrence
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

-- The redundant column realization is zero on a zero kernel and spans exactly the actual transformed kernel.
theorem actual_projected_kernel_columns (p q m : ℕ) (e : Fin m ≃ Fin (p+(q+1)))
    (truth : Vec (p+(q+1))) (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ) :
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∀ i : Fin m,∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(fun a=>(Γ*(1-P) : Matrix (Fin (p+(q+1))) (Fin m) ℝ) a i)=0 := by
  dsimp only
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  have hPi:P*P=P:=(pulled_projection_properties e (rangeProjection G hG)
    (range_projection_symmetric G hG) (range_projection_idempotent G hG)).2
  intro i
  have hzero:P*ᵥ((1-P)*ᵥPi.single i (1:ℝ))=0 := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,hPi,sub_self,Matrix.zero_mulVec]
  have hk:actualKernelNumerator p q truth (Γ*ᵥ((1-P)*ᵥPi.single i (1:ℝ)))=0 :=
    (actual_rectangular_projection_kernel p q m e truth Γ _).mp hzero
  have hcol:Γ*ᵥ((1-P)*ᵥPi.single i (1:ℝ))=(fun a=>(Γ*(1-P) : Matrix (Fin (p+(q+1))) (Fin m) ℝ) a i) := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_single_one]
    rfl
  rw [hcol] at hk
  exact (actual_finite_kernel_iff_numerator_zero p q truth _).mpr hk

theorem kernel_boundary_state_zero (p q m : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    actualKernelBoundaryState p q m truth (0:Matrix (Fin (p+(q+1))) (Fin m) ℝ) s₀ r w N=0 := by
  ext j
  rcases j with ⟨i,j⟩
  cases j with
  | inl j=>
    have hz:(impulseInputPolynomial p q (fun a=>(0:Matrix (Fin (p+(q+1))) (Fin m) ℝ) a i))=0:=by
      simp [impulseInputPolynomial]
    have hj:=j.isLt
    simp only [hz,neg_zero,Polynomial.natDegree_zero] at hj
    omega
  | inr j=>
    simp only [actualKernelBoundaryState,GramCov.RecordMeasure.boundaryState,Matrix.zero_apply,
      dotProduct_zero,GramCov.RecordMeasure.causalSignal]
    split_ifs <;> simp [dotProduct]

end Paper002.Moment.BurstWindow
