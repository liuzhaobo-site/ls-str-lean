import LegacyPaper002.BurstKernelInjective
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

theorem input_polynomial_matrix_apply (p q m : ℕ) (V : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (x : Vec m) :
    impulseInputPolynomial p q (V*ᵥx)=∑ i : Fin m,Polynomial.C (x i)*impulseInputPolynomial p q (fun j => V j i) := by
  rw [input_polynomial_ofFn]
  have hv : (fun j : Fin (q+1) => (V*ᵥx) (Fin.natAdd p j))=
      ∑ i : Fin m,x i • (fun j : Fin (q+1) => V (Fin.natAdd p j) i) := by
    ext j
    simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hv,map_sum]
  simp only [map_smul,Polynomial.smul_eq_C_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [input_polynomial_ofFn]

theorem kernel_filter_finite_detection (p q : ℕ) (truth v : Vec (p+(q+1)))
    (hB : impulseInputPolynomial p q truth≠0) (hker : actualKernelNumerator p q truth v=0)
    (g : ℕ → ℝ) (hseries : (impulseInputPolynomial p q truth : PowerSeries ℝ)*PowerSeries.mk g=
      -(impulseInputPolynomial p q v : PowerSeries ℝ)) (hz : ∀ j≤q,g j=0) : v=0 := by
  have hzero (j : Fin (q+1)) : v (Fin.natAdd p j)=0 := by
    have hh := congrArg (PowerSeries.coeff j.val) hseries
    have hprod : PowerSeries.coeff j.val ((impulseInputPolynomial p q truth : PowerSeries ℝ)*PowerSeries.mk g)=0 := by
      rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_eq_zero
      intro i hi
      rw [PowerSeries.coeff_mk,hz (j.val-i) (by omega),mul_zero]
    rw [hprod,map_neg,Polynomial.coeff_coe,input_polynomial_ofFn,
      Polynomial.ofFn_coeff_eq_val_of_lt _ j.isLt] at hh
    simpa using hh.symm
  have hI : impulseInputPolynomial p q v=0 := by
    unfold impulseInputPolynomial
    apply Finset.sum_eq_zero
    intro j hj
    rw [hzero j,map_zero,zero_mul]
  exact kernel_input_zero_implies_zero p q truth v hB hker hI

theorem finite_kernel_noise_gram_positive (p q m : ℕ) (truth : Vec (p+(q+1)))
    (hB : impulseInputPolynomial p q truth≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (hV : Function.Injective (fun x : Vec m => V*ᵥx))
    (hker : ∀ x : Vec m,actualKernelNumerator p q truth (V*ᵥx)=0)
    (g : ℕ → Vec m)
    (hseries : ∀ x : Vec m,(impulseInputPolynomial p q truth : PowerSeries ℝ)*
      PowerSeries.mk (fun n => g n ⬝ᵥx)=-(impulseInputPolynomial p q (V*ᵥx) : PowerSeries ℝ)) :
    (GramCov.referenceGram (fun j : Fin (q+1) => g j.val)).PosDef := by
  have hp := GramCov.reference_gram_positive (fun j : Fin (q+1) => g j.val)
  constructor
  · exact hp.1
  · intro x hx
    have hnon : 0≤x ⬝ᵥ(GramCov.referenceGram (fun j : Fin (q+1) => g j.val)*ᵥx) := by
      simpa only [star_trivial] using hp.2 x
    by_contra hb
    have hz : (∑ j : Fin (q+1),(g j.val ⬝ᵥx)^2)=0 := by
      have he : x ⬝ᵥ(GramCov.referenceGram (fun j : Fin (q+1) => g j.val)*ᵥx)=0 := by
        exact le_antisymm (by simpa only [star_trivial,not_lt] using hb) hnon
      rwa [GramCov.reference_gram_quadratic] at he
    have hcoeff (j : ℕ) (hj : j≤q) : g j ⬝ᵥx=0 := by
      have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (g i.val ⬝ᵥx))).mp hz ⟨j,by omega⟩ (Finset.mem_univ _)
      exact sq_eq_zero_iff.mp he
    have hzero := kernel_filter_finite_detection p q truth (V*ᵥx) hB (hker x)
      (fun n => g n ⬝ᵥx) (hseries x) hcoeff
    have hx0 : x=0 := hV (by simpa only [Matrix.mulVec_zero] using hzero)
    exact hx hx0

theorem scalar_series_dot (m : ℕ) (g : ℕ → Vec m) (x : Vec m) :
    PowerSeries.mk (fun n => g n ⬝ᵥx)=∑ i : Fin m,PowerSeries.C (x i)*PowerSeries.mk (fun n => g n i) := by
  ext n
  simp only [map_sum,PowerSeries.coeff_mk,PowerSeries.coeff_C_mul,dotProduct]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem actual_kernel_basis_noise_covariance (p q m : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (hV : Function.Injective (fun x : Vec m => V*ᵥx))
    (hker : ∀ i : Fin m,∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(fun k => V k i)=0) :
    ∃ g : ℕ → Vec m,g 0=0 ∧
      (∀ i : Fin m,Summable (fun n : ℕ => |g n i|)) ∧
      (∀ i : Fin m,∃ a C : ℝ,0<a ∧ a<1 ∧ 0<C ∧ ∀ n : ℕ,|g n i|≤C*a^n) ∧
      (GramCov.referenceGram (fun j : Fin (q+1) => g j.val)).PosDef ∧
      ∀ i : Fin m,∀ (s₀ : ClosedState p q) (r w : ℕ → ℝ),
        ∃ h : ℕ → ℝ,∃ a C : ℝ,0<a ∧ a<1 ∧ 0≤C ∧
          (∀ n : ℕ,|h n|≤C*a^n) ∧
          ∀ n : ℕ,closedTrajectory p q truth s₀ r w n ⬝ᵥ(fun k => V k i)=
            (∑ j∈Finset.range (n+1),g j i*w (n-j))+h n := by
  classical
  have hex (i : Fin m) := actual_kernel_noise_representation p q truth (fun k => V k i) hmin (hker i)
  choose G hG0 hGs hGa hGB hGr using hex
  let g : ℕ → Vec m := fun n i => G i n
  have hsum (x : Vec m) : (impulseInputPolynomial p q truth : PowerSeries ℝ)*
      PowerSeries.mk (fun n => g n ⬝ᵥx)=-(impulseInputPolynomial p q (V*ᵥx) : PowerSeries ℝ) := by
    rw [scalar_series_dot,Finset.mul_sum,input_polynomial_matrix_apply]
    change (∑ i : Fin m,(impulseInputPolynomial p q truth : PowerSeries ℝ)*
      (PowerSeries.C (x i)*PowerSeries.mk (fun n => g n i)))=
      -Polynomial.coeToPowerSeries.ringHom (∑ i : Fin m,Polynomial.C (x i)*impulseInputPolynomial p q (fun k => V k i))
    rw [map_sum]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_mul,Polynomial.coe_C]
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    change (impulseInputPolynomial p q truth : PowerSeries ℝ)*(PowerSeries.C (x i)*PowerSeries.mk (G i))=
      -(PowerSeries.C (x i)*(impulseInputPolynomial p q (fun k => V k i) : PowerSeries ℝ))
    calc
      _=PowerSeries.C (x i)*((impulseInputPolynomial p q truth : PowerSeries ℝ)*PowerSeries.mk (G i)) := by ring
      _=_ := by rw [hGB i,mul_neg]
  have hk (x : Vec m) : actualKernelNumerator p q truth (V*ᵥx)=0 := by
    apply (actual_finite_kernel_iff_numerator_zero p q truth (V*ᵥx)).mp
    intro j hj
    change (∑ k,actualInputImpulse p q truth j k*(∑ i,V k i*x i))=0
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    calc
      (∑ k,actualInputImpulse p q truth j k*(V k i*x i))=
          (actualInputImpulse p q truth j ⬝ᵥ(fun k => V k i))*x i := by
        simp only [dotProduct,Finset.sum_mul,mul_assoc]
      _=0 := by rw [hker i j hj,zero_mul]
  refine ⟨g,?_,hGs,hGa,finite_kernel_noise_gram_positive p q m truth
    (minimum_phase_input_nonzero p q truth hmin) V hV hk g hsum,hGr⟩
  ext i
  exact hG0 i

end Paper002.Moment.BurstWindow
