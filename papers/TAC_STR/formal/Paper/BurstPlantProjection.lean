import Paper.BurstPlantHomogeneous
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

-- latex/main.tex:291-296. The same actual ΠK=I-ΠQ used in the burst lower bound has the retained homogeneous-energy state estimate.
theorem plant_projected_kernel_homogeneous_energy (p q m : ℕ) (e : Fin m ≃ Fin (p+(q+1)))
    (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ) :
    let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let G:=actualImpulseGram p q truth Γs (p+(q+1))
    let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
    let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
    let VK:=Γ*(1-P)
    ∃ C : ℝ,0<C ∧ ∀ (Y U : ℤ → ℝ) (w : ℕ → ℝ)
      (hplant : ∀ n : ℕ,GramCov.SourceWeak.polynomialFilter (1-impulseOutputPolynomial p q truth) Y (n:ℤ)=
        GramCov.SourceWeak.polynomialFilter (impulseInputPolynomial p q truth) U (n:ℤ)+w n) (N : ℕ),
      (∀ n : ℕ,w (N+n)=0) →
      Summable (fun n : ℕ=>‖WithLp.toLp 2 ((1-P)*ᵥ(Γᵀ*ᵥphysicalSignalRegressor p q Y U (N+n)))‖^2) ∧
      (∑' n : ℕ,‖WithLp.toLp 2 ((1-P)*ᵥ(Γᵀ*ᵥphysicalSignalRegressor p q Y U (N+n)))‖^2)≤
        C*‖WithLp.toLp 2 (plantKernelBoundaryState p q m truth VK Y U w N)‖^2 := by
  dsimp only
  let Γs:=Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
  let G:=actualImpulseGram p q truth Γs (p+(q+1))
  let hG:=actual_impulse_gram_positive p q truth Γs (p+(q+1))
  let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  have hPs : Pᵀ=P:=(pulled_projection_properties e (rangeProjection G hG)
    (range_projection_symmetric G hG) (range_projection_idempotent G hG)).1
  have he (x : Vec (p+(q+1))) : (Γ*(1-P))ᵀ*ᵥx=(1-P)*ᵥ(Γᵀ*ᵥx) := by
    rw [Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_one,hPs,←Matrix.mulVec_mulVec]
  have hker:=actual_projected_kernel_columns p q m e truth Γ
  have hh:=plant_kernel_homogeneous_energy p q m truth hmin (Γ*(1-P)) hker
  simpa only [he] using hh

end Paper002.Moment.BurstWindow
