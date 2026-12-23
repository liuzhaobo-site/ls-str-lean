import Paper.BurstKernelFullClaim
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure

-- latex/main.tex:291-296, original q=1 has no kernel state, at every initial and later time.
theorem full_kernel_state_zero (p q m : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    actualFullKernelState p q m truth (0:Matrix (Fin (p+(q+1))) (Fin m) ℝ) s₀ r w N=0 := by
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
    have ho : impulseOutputPolynomial p q (fun a=>(0:Matrix (Fin (p+(q+1))) (Fin m) ℝ) a i)=0:=by simp [impulseOutputPolynomial]
    have hi : impulseInputPolynomial p q (fun a=>(0:Matrix (Fin (p+(q+1))) (Fin m) ℝ) a i)=0:=by simp [impulseInputPolynomial]
    change observedKernelResponse p q truth (fun a=>(0:Matrix (Fin (p+(q+1))) (Fin m) ℝ) a i) s₀ r w ((N:ℤ)-(j.val:ℤ)-1)=0
    simp only [observedKernelResponse,ho,hi,map_zero,LinearMap.zero_apply,Pi.add_apply,Pi.zero_apply,add_zero]

theorem actual_one_input_projected_state_zero (p m : ℕ) (e : Fin m ≃ Fin (p+(0+1)))
    (truth : Vec (p+(0+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p 0 truth)≠0)
    (Γ : Matrix (Fin (p+(0+1))) (Fin m) ℝ) (hΓ : Function.Injective (fun x : Vec m=>Γ*ᵥx)) :
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(0+1)))) e Γ
    let G:=actualImpulseGram p 0 truth Γs (p+(0+1))
    let hG:=actual_impulse_gram_positive p 0 truth Γs (p+(0+1))
    let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    ∀ (s₀ : ClosedState p 0) (r w : ℕ → ℝ) (N : ℕ),
      actualFullKernelState p 0 m truth (Γ*(1-P)) s₀ r w N=0 := by
  dsimp only
  have hh:=actual_kernel_filter_and_full_homogeneous p 0 m e truth hmin Γ hΓ 1 (by norm_num)
  have hP:=hh.2.2.2.2.1 rfl
  intro s₀ r w N
  rw [hP,sub_self,Matrix.mul_zero]
  exact full_kernel_state_zero p 0 m truth s₀ r w N
end Paper002.Moment.BurstWindow
