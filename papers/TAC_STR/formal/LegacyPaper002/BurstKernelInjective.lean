import LegacyPaper002.BurstKernelNoise
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak

theorem minimum_phase_input_nonzero (p q : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0) :
    impulseInputPolynomial p q truth≠0 := by
  obtain ⟨c,hc0,hcs,hgeom,hinv⟩ := minimum_phase_causal_inverse _ hmin
  intro hz
  rw [hz,Polynomial.coe_zero,zero_mul] at hinv
  exact zero_ne_one hinv

theorem kernel_input_zero_implies_zero (p q : ℕ) (truth v : Vec (p+(q+1)))
    (hB : impulseInputPolynomial p q truth≠0)
    (hker : actualKernelNumerator p q truth v=0) (hI : impulseInputPolynomial p q v=0) : v=0 := by
  have hO : impulseOutputPolynomial p q v=0 := by
    simp only [actualKernelNumerator,hI,mul_zero,zero_add] at hker
    exact (mul_eq_zero.mp hker).resolve_left hB
  have hIfn : Polynomial.ofFn (q+1) (fun j => v (Fin.natAdd p j))=0 := by
    simpa only [input_polynomial_ofFn] using hI
  have hOfn : Polynomial.ofFn p (fun i => v (Fin.castAdd (q+1) i))=0 := by
    rw [output_polynomial_ofFn] at hO
    exact (mul_eq_zero.mp hO).resolve_left Polynomial.X_ne_zero
  have hIv : (fun j : Fin (q+1) => v (Fin.natAdd p j))=0 := Polynomial.injective_ofFn (q+1) (by simpa using hIfn)
  have hOv : (fun i : Fin p => v (Fin.castAdd (q+1) i))=0 := Polynomial.injective_ofFn p (by simpa using hOfn)
  ext k
  induction k using Fin.addCases with
  | left i => exact congrFun hOv i
  | right j => exact congrFun hIv j

end Paper002.Moment.BurstWindow
