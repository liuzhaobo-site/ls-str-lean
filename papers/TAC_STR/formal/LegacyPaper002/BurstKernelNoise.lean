import LegacyPaper002.BurstKernelTransfer
import Paper.SourceKernel
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak

theorem kernel_input_zero_constant (p q : ℕ) (truth v : Vec (p+(q+1)))
    (hker : ∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥv=0) :
    (impulseInputPolynomial p q v).coeff 0=0 := by
  have hh := congrArg (fun P : ℝ[X] => P.coeff 0)
    ((actual_finite_kernel_iff_numerator_zero p q truth v).mp hker)
  simpa only [actualKernelNumerator,Polynomial.coeff_add,Polynomial.mul_coeff_zero,
    Polynomial.coeff_sub,Polynomial.coeff_one_zero,output_polynomial_zero_constant,
    sub_zero,one_mul,mul_zero,add_zero,Polynomial.coeff_zero] using hh

theorem actual_kernel_noise_representation (p q : ℕ) (truth v : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (hker : ∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥv=0) :
    ∃ g : ℕ → ℝ,g 0=0 ∧ Summable (fun n : ℕ => |g n|) ∧
      (∃ a C : ℝ,0<a ∧ a<1 ∧ 0<C ∧ ∀ n : ℕ,|g n|≤C*a^n) ∧
      (impulseInputPolynomial p q truth : PowerSeries ℝ)*PowerSeries.mk g=
        -(impulseInputPolynomial p q v : PowerSeries ℝ) ∧
      ∀ (s₀ : ClosedState p q) (r w : ℕ → ℝ),
        ∃ h : ℕ → ℝ,∃ a C : ℝ,0<a ∧ a<1 ∧ 0≤C ∧
          (∀ n : ℕ,|h n|≤C*a^n) ∧
          ∀ n : ℕ,closedTrajectory p q truth s₀ r w n ⬝ᵥv=
            (∑ j∈Finset.range (n+1),g j*w (n-j))+h n := by
  let B := impulseInputPolynomial p q truth
  let I := impulseInputPolynomial p q v
  obtain ⟨g,hg,hgeom,hseries⟩ := minimum_phase_rational_real_kernel (-I) B hmin
  have hginv := rational_kernel_formal_series (-I) B g hg hmin hseries
  rw [Polynomial.coe_neg] at hginv
  obtain ⟨c₀,hc₀,hcs₀,hgeom₀,hinv₀⟩ := minimum_phase_causal_inverse B hmin
  have hB0 : B.coeff 0≠0 := by
    have hh := congrArg PowerSeries.constantCoeff hinv₀
    simp only [map_mul,Polynomial.constantCoeff_coe,PowerSeries.constantCoeff_mk,map_one] at hh
    intro hz
    rw [hz,zero_mul] at hh
    exact zero_ne_one hh
  have hg0 : g 0=0 := by
    have hh := congrArg PowerSeries.constantCoeff hginv
    have hI0 := kernel_input_zero_constant p q truth v hker
    change I.coeff 0=0 at hI0
    simp only [map_mul,Polynomial.constantCoeff_coe,PowerSeries.constantCoeff_mk,map_neg,hI0,neg_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hB0
  refine ⟨g,hg0,hg,hgeom,hginv,fun s₀ r w => ?_⟩
  obtain ⟨c,E,a,C,ha,ha1,hC,hcs,hinv,hf,htail⟩ := actual_kernel_stable_transfer p q truth v hmin hker s₀ r w
  have hcg : PowerSeries.mk c*(-(I:PowerSeries ℝ))=PowerSeries.mk g := by
    calc
      PowerSeries.mk c*(-(I:PowerSeries ℝ))=PowerSeries.mk c*((B:PowerSeries ℝ)*PowerSeries.mk g) := by rw [hginv]
      _=((B:PowerSeries ℝ)*PowerSeries.mk c)*PowerSeries.mk g := by ring
      _=PowerSeries.mk g := by rw [hinv,one_mul]
  have hs : PowerSeries.mk (fun n => closedTrajectory p q truth s₀ r w n ⬝ᵥv)=
      PowerSeries.mk g*PowerSeries.mk w+PowerSeries.mk c*(E:PowerSeries ℝ) := by
    rw [hf,mul_add,←mul_assoc,hcg]
  refine ⟨fun n => PowerSeries.coeff n (PowerSeries.mk c*(E:PowerSeries ℝ)),a,C,ha,ha1,hC,htail,fun n => ?_⟩
  have hh := congrArg (PowerSeries.coeff n) hs
  simpa only [PowerSeries.coeff_mk,map_add,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,PowerSeries.coeff_mk] using hh

theorem actual_transformed_kernel_noise_representation (p q : ℕ) (truth : Vec (p+(q+1)))
    (Γ : Mat (p+(q+1))) (v : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (hker : ∀ j<p+(q+1),(Γᵀ*ᵥactualInputImpulse p q truth j) ⬝ᵥv=0) :
    ∃ g : ℕ → ℝ,g 0=0 ∧ Summable (fun n : ℕ => |g n|) ∧
      (∃ a C : ℝ,0<a ∧ a<1 ∧ 0<C ∧ ∀ n : ℕ,|g n|≤C*a^n) ∧
      (impulseInputPolynomial p q truth : PowerSeries ℝ)*PowerSeries.mk g=
        -(impulseInputPolynomial p q (Γ*ᵥv) : PowerSeries ℝ) ∧
      ∀ (s₀ : ClosedState p q) (r w : ℕ → ℝ),
        ∃ h : ℕ → ℝ,∃ a C : ℝ,0<a ∧ a<1 ∧ 0≤C ∧
          (∀ n : ℕ,|h n|≤C*a^n) ∧
          ∀ n : ℕ,(Γᵀ*ᵥclosedTrajectory p q truth s₀ r w n) ⬝ᵥv=
            (∑ j∈Finset.range (n+1),g j*w (n-j))+h n := by
  have hz : ∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(Γ*ᵥv)=0 := by
    simpa only [transpose_mulVec_dot] using hker
  simpa only [transpose_mulVec_dot] using actual_kernel_noise_representation p q truth (Γ*ᵥv) hmin hz

end Paper002.Moment.BurstWindow
