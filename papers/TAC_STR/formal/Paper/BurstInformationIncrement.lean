import Paper.BurstKernelWindowInformation
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure

-- latex/main.tex:1006-1011, C.3. The empirical window is exactly the original LS information increment.
theorem rectangular_signal_pairing {d m : ℕ} (Γ : Matrix (Fin d) (Fin m) ℝ) (f : Vec d) (x : Vec m) :
    f ⬝ᵥ(Γ*ᵥx)=(Γᵀ*ᵥf) ⬝ᵥx := by
  rw [dotProduct_mulVec,Matrix.mulVec_transpose]

theorem actual_information_window_quadratic (p q m : ℕ) (truth : Vec (p+(q+1)))
    (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (s₀ : ClosedState p q) (r w : ℕ → ℝ)
    (N t : ℕ) (x : Vec m) :
    x ⬝ᵥ((Γᵀ*((closedRun p q truth s₀ r w (N+t)).1.2-(closedRun p q truth s₀ r w N).1.2)*Γ)*ᵥx)=
      ∑ n∈Finset.range t,((Γᵀ*ᵥclosedTrajectory p q truth s₀ r w (N+n)) ⬝ᵥx)^2 := by
  rw [GramCov.LocalEnergy.rectangular_congruence_pairing,Matrix.sub_mulVec,dotProduct_sub,
    closed_information,closed_information,information_quadratic,information_quadratic,Finset.sum_range_add]
  simp_rw [rectangular_signal_pairing Γ]
  ring

theorem projected_information_lower {m : ℕ} (P M : Mat m) (hPs : Pᵀ=P) (hPi : P*P=P) (L : ℝ)
    (hb : ∀ x : Vec m,P*ᵥx=0 → L*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M*ᵥx)) :
    ∀ v : Vec m,L*(v ⬝ᵥ((1-P)*ᵥv))≤v ⬝ᵥ(((1-P)*M*(1-P))*ᵥv) := by
  have hs : (1-P)ᵀ=1-P:=by rw [Matrix.transpose_sub,Matrix.transpose_one,hPs]
  have hi : (1-P)*(1-P)=1-P:=by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hPi]
    abel
  intro v
  have hk : P*ᵥ((1-P)*ᵥv)=0:=by rw [Matrix.mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,hPi,sub_self,Matrix.zero_mulVec]
  have hh:=hb ((1-P)*ᵥv) hk
  rw [GramCov.projection_squared_norm (1-P) hs hi] at hh
  have he:=GramCov.LocalEnergy.rectangular_congruence_pairing (1-P) M v
  rw [hs] at he
  rw [he]
  exact hh
end Paper002.Moment.BurstWindow
