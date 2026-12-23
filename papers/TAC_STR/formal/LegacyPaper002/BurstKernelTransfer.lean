import LegacyPaper002.BurstSignals
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak

theorem actual_projection_filter_pairing (p q : ℕ) (truth v : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) (n : ℕ) :
    closedTrajectory p q truth s₀ r w n ⬝ᵥv=
      (polynomialFilter (impulseOutputPolynomial p q v) (actualOutputSignal p q truth s₀ r w)+
        polynomialFilter (impulseInputPolynomial p q v) (actualInputSignal p q truth s₀ r w)) (n:ℤ) := by
  rw [Pi.add_apply,output_polynomial_ofFn,input_polynomial_ofFn,polynomial_filter_composition,
    polynomial_filter_X,polynomial_filter_ofFn,polynomial_filter_ofFn,
    actual_regressor_signal_coordinates,dotProduct,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have he : (n:ℤ)-(i.val:ℤ)-1=(n:ℤ)-1-(i.val:ℤ) := by ring
    rw [he]
    ring
  · apply Finset.sum_congr rfl
    intro j hj
    ring

theorem actual_signal_plant_equation (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : ClosedState p q)
    (r w : ℕ → ℝ) (n : ℕ) :
    polynomialFilter (1-impulseOutputPolynomial p q truth) (actualOutputSignal p q truth s₀ r w) (n:ℤ)=
      polynomialFilter (impulseInputPolynomial p q truth) (actualInputSignal p q truth s₀ r w) (n:ℤ)+
        actualNoiseSignal w (n:ℤ) := by
  have hp := actual_projection_filter_pairing p q truth truth s₀ r w n
  rw [map_sub,map_one]
  change (closedTrajectory p q truth s₀ r w n ⬝ᵥtruth+w n)-
    polynomialFilter (impulseOutputPolynomial p q truth) (actualOutputSignal p q truth s₀ r w) (n:ℤ)=_
  simp only [Pi.add_apply] at hp
  change _=polynomialFilter (impulseInputPolynomial p q truth) (actualInputSignal p q truth s₀ r w) (n:ℤ)+w n
  linarith

theorem kernel_filter_elimination (A B O I : ℝ[X]) (hN : A*I+B*O=0) (Y U W : Signal) :
    polynomialFilter B (polynomialFilter O Y+polynomialFilter I U)=
      -polynomialFilter I W-polynomialFilter I (polynomialFilter A Y-polynomialFilter B U-W) := by
  letI := signalPolynomialModule
  change B • (O • Y+I • U)= -(I • W)-I • (A • Y-B • U-W)
  have he : B • U=A • Y-W-(A • Y-B • U-W) := by abel
  calc
    B • (O • Y+I • U)=(B*O) • Y+I • (B • U) := by
      simp only [smul_add,smul_smul]
      rw [mul_comm B I]
    _=(B*O) • Y+I • (A • Y-W-(A • Y-B • U-W)) := congrArg (fun z : Signal => (B*O) • Y+I • z) he
    _=(A*I+B*O) • Y-(I • W)-I • (A • Y-B • U-W) := by
      simp only [smul_sub,smul_smul,add_smul]
      rw [mul_comm A I]
      abel
    _= -(I • W)-I • (A • Y-B • U-W) := by rw [hN,zero_smul,zero_sub]

theorem actual_kernel_stable_transfer (p q : ℕ) (truth v : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (hker : ∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥv=0)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) :
    ∃ c : ℕ → ℝ,∃ E : ℝ[X],∃ a C : ℝ,0<a ∧ a<1 ∧ 0≤C ∧
      Summable (fun n : ℕ => |c n|) ∧
      (impulseInputPolynomial p q truth : PowerSeries ℝ)*PowerSeries.mk c=1 ∧
      PowerSeries.mk (fun n => closedTrajectory p q truth s₀ r w n ⬝ᵥv)=
        PowerSeries.mk c*(-(impulseInputPolynomial p q v : PowerSeries ℝ)*PowerSeries.mk w+(E:PowerSeries ℝ)) ∧
      ∀ n : ℕ,|PowerSeries.coeff n (PowerSeries.mk c*(E:PowerSeries ℝ))|≤C*a^n := by
  let A := 1-impulseOutputPolynomial p q truth
  let B := impulseInputPolynomial p q truth
  let O := impulseOutputPolynomial p q v
  let I := impulseInputPolynomial p q v
  let Y := actualOutputSignal p q truth s₀ r w
  let U := actualInputSignal p q truth s₀ r w
  let W := actualNoiseSignal w
  let f := polynomialFilter O Y+polynomialFilter I U
  let R := polynomialFilter A Y-polynomialFilter B U-W
  have hN : A*I+B*O=0 := (actual_finite_kernel_iff_numerator_zero p q truth v).mp hker
  have hR (n : ℕ) : R (n:ℤ)=0 := by
    have hh := actual_signal_plant_equation p q truth s₀ r w n
    change polynomialFilter A Y (n:ℤ)=polynomialFilter B U (n:ℤ)+W (n:ℤ) at hh
    change polynomialFilter A Y (n:ℤ)-polynomialFilter B U (n:ℤ)-W (n:ℤ)=0
    linarith
  have heq (n : ℕ) : polynomialFilter B f (n:ℤ)=polynomialFilter (0:ℝ[X]) Y (n:ℤ)-
      polynomialFilter I W (n:ℤ)-polynomialFilter I R (n:ℤ) := by
    have hh := congrFun (kernel_filter_elimination A B O I hN Y U W) (n:ℤ)
    simpa only [map_zero,LinearMap.zero_apply,Pi.sub_apply,Pi.neg_apply,Pi.zero_apply,zero_sub] using hh
  obtain ⟨c,E,a,C,ha,ha1,hC,hcs,hinv,hseries,htail⟩ := minimum_phase_transfer_with_history B 0 I f Y W R hmin hR heq
  refine ⟨c,E,a,C,ha,ha1,hC,hcs,hinv,?_,htail⟩
  have hf : PowerSeries.mk (fun n : ℕ => f (n:ℤ))=
      PowerSeries.mk (fun n => closedTrajectory p q truth s₀ r w n ⬝ᵥv) := by
    ext n
    simpa only [PowerSeries.coeff_mk] using (actual_projection_filter_pairing p q truth v s₀ r w n).symm
  rw [hf] at hseries
  simpa only [Polynomial.coe_zero,zero_mul,zero_sub,neg_mul] using hseries

end Paper002.Moment.BurstWindow
