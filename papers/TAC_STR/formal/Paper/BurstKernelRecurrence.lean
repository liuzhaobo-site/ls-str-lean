import Paper.BurstKernelState
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace GramCov.RecordMeasure
open GramCov.SourceWeak

-- Zero direct term is the actual g_0=0 property, so this uses past innovation lags only.
theorem strict_boundary_output (P B : ℝ[X]) (h y : ℤ → ℝ) (t : ℤ)
    (hB : B.coeff 0≠0) (hP : P.coeff 0=0)
    (heq : polynomialFilter B y t=polynomialFilter P h t) :
    y t=boundaryOutputLinear P B (boundaryState P B h y t) := by
  rw [boundary_output_apply]
  apply (eq_inv_mul_iff_mul_eq₀ hB).mpr
  rw [polynomial_filter_coefficients,polynomial_filter_coefficients,
    Finset.sum_range_succ',Finset.sum_range_succ'] at heq
  simp only [Nat.cast_zero,sub_zero,hP,zero_mul,zero_add] at heq
  have hshift (f : ℤ → ℝ) (Q : ℝ[X]) :
      (∑ i∈Finset.range Q.natDegree,Q.coeff (i+1)*f (t-((i+1:ℕ):ℤ)))=
        ∑ i∈Finset.range Q.natDegree,Q.coeff (i+1)*f (t-(i:ℤ)-1) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
    push_cast
    ring
  rw [hshift y B,hshift h P] at heq
  linarith

noncomputable def strictBoundaryInput (P B : ℝ[X]) : BoundaryCoordinates P B :=
  Sum.elim (fun i : Fin P.natDegree=>if i.val=0 then 1 else 0) (fun _=>0)

theorem strict_boundary_state_step (P B : ℝ[X]) (h y : ℤ → ℝ) (t : ℤ)
    (hB : B.coeff 0≠0) (hP : P.coeff 0=0)
    (heq : polynomialFilter B y t=polynomialFilter P h t) :
    boundaryState P B h y (t+1)=boundaryStepLinear P B (boundaryState P B h y t)+
      h t • strictBoundaryInput P B := by
  funext j
  cases j with
  | inl i=>
    by_cases hi : (0:ℕ) < i.val
    · simp only [boundaryStepLinear,LinearMap.pi_apply,dif_pos hi,LinearMap.proj_apply,boundaryState,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul,strictBoundaryInput,Sum.elim_inl,if_neg (by omega : ¬i.val=0),mul_zero,add_zero]
      congr 1
      omega
    · have hi0 : i.val=0 :=by omega
      simp [boundaryStepLinear,boundaryState,strictBoundaryInput,hi0]
  | inr i=>
    by_cases hi : (0:ℕ) < i.val
    · simp only [boundaryStepLinear,LinearMap.pi_apply,dif_pos hi,LinearMap.proj_apply,boundaryState,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul,strictBoundaryInput,Sum.elim_inr,mul_zero,add_zero]
      congr 1
      omega
    · have hi0 : i.val=0 :=by omega
      simp only [boundaryStepLinear,LinearMap.pi_apply,dif_neg hi,boundaryState,hi0,Nat.cast_zero,sub_zero,
        add_sub_cancel_right,Pi.add_apply,Pi.smul_apply,smul_eq_mul,strictBoundaryInput,Sum.elim_inr,mul_zero,add_zero]
      exact strict_boundary_output P B h y t hB hP heq

end GramCov.RecordMeasure
namespace Paper002.Moment.BurstWindow
open GramCov.RecordMeasure GramCov.SourceWeak

-- latex/main.tex:280-296. No transient is dropped: after q, the real kernel row obeys this exact finite denominator equation.
theorem actual_kernel_causal_recurrence (p q : ℕ) (truth v : Vec (p+(q+1)))
    (hker : ∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥv=0)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) (hN : q≤N) :
    polynomialFilter (impulseInputPolynomial p q truth)
      (causalSignal (fun n=>closedTrajectory p q truth s₀ r w n ⬝ᵥv)) (N:ℤ)=
    polynomialFilter (-(impulseInputPolynomial p q v)) (actualNoiseSignal w) (N:ℤ) := by
  have hh:=actual_kernel_finite_filter p q truth v hker s₀ r w (N-q)
  rw [show N-q+q=N by omega] at hh
  rw [map_neg]
  change _= -polynomialFilter (impulseInputPolynomial p q v) (actualNoiseSignal w) (N:ℤ)
  simp only [input_polynomial_ofFn,polynomial_filter_ofFn]
  have he (j : Fin (q+1)) : (N:ℤ)-(j.val:ℤ)=((N-j.val:ℕ):ℤ) := by omega
  simp_rw [he]
  simpa only [causalSignal,Int.natCast_nonneg,if_true,Int.toNat_natCast,actualNoiseSignal] using hh

theorem actual_kernel_filter_state_step (p q : ℕ) (truth v : Vec (p+(q+1)))
    (hB : (impulseInputPolynomial p q truth).coeff 0≠0)
    (hker : ∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥv=0)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) (hN : q≤N) :
    let P:= -(impulseInputPolynomial p q v)
    let B:=impulseInputPolynomial p q truth
    let f:=causalSignal (fun n=>closedTrajectory p q truth s₀ r w n ⬝ᵥv)
    boundaryState P B (actualNoiseSignal w) f ((N:ℤ)+1)=
      boundaryStepLinear P B (boundaryState P B (actualNoiseSignal w) f (N:ℤ))+
        w N • strictBoundaryInput P B := by
  dsimp only
  have hP : (-(impulseInputPolynomial p q v)).coeff 0=0 := by
    rw [Polynomial.coeff_neg,kernel_input_zero_constant p q truth v hker,neg_zero]
  exact strict_boundary_state_step _ _ _ _ _ hB hP
    (actual_kernel_causal_recurrence p q truth v hker s₀ r w N hN)

end Paper002.Moment.BurstWindow
