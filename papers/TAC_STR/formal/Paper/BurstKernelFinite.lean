import Paper.BurstKernelCovariance
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak

-- Source: latex/main.tex:280-291. Past q steps all plant residuals vanish,
-- including arbitrary finite histories, so no initial moment is required.
theorem actual_kernel_finite_filter (p q : ℕ) (truth v : Vec (p+(q+1)))
    (hker : ∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥv=0)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    (∑ j : Fin (q+1),truth (Fin.natAdd p j)*
      (closedTrajectory p q truth s₀ r w (n+q-j.val) ⬝ᵥv))=
      -(∑ j : Fin (q+1),v (Fin.natAdd p j)*w (n+q-j.val)) := by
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
  have hR (k : ℕ) : R (k:ℤ)=0 := by
    have hh := actual_signal_plant_equation p q truth s₀ r w k
    change polynomialFilter A Y (k:ℤ)=polynomialFilter B U (k:ℤ)+W (k:ℤ) at hh
    change polynomialFilter A Y (k:ℤ)-polynomialFilter B U (k:ℤ)-W (k:ℤ)=0
    linarith
  have hf (k : ℕ) : f (k:ℤ)=closedTrajectory p q truth s₀ r w k ⬝ᵥv :=
    (actual_projection_filter_pairing p q truth v s₀ r w k).symm
  have hs (j : Fin (q+1)) : ((n+q:ℕ):ℤ)-(j.val:ℤ)=((n+q-j.val:ℕ):ℤ) := by omega
  have hh := congrFun (kernel_filter_elimination A B O I hN Y U W) ((n+q:ℕ):ℤ)
  change polynomialFilter B f ((n+q:ℕ):ℤ)=
    -polynomialFilter I W ((n+q:ℕ):ℤ)-polynomialFilter I R ((n+q:ℕ):ℤ) at hh
  dsimp only [B,I] at hh
  simp only [input_polynomial_ofFn,polynomial_filter_ofFn] at hh
  simp_rw [hs,hf,hR] at hh
  simpa only [mul_zero,Finset.sum_const_zero,sub_zero,actualNoiseSignal] using hh

theorem kernel_input_coefficient_injective (p q m : ℕ) (truth : Vec (p+(q+1)))
    (hB : impulseInputPolynomial p q truth≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (hV : Function.Injective (fun x : Vec m => V*ᵥx))
    (hker : ∀ x : Vec m,actualKernelNumerator p q truth (V*ᵥx)=0) :
    Function.Injective (fun x : Vec m => fun j : Fin (q+1) => (V*ᵥx) (Fin.natAdd p j)) := by
  intro x y hxy
  have hI : impulseInputPolynomial p q (V*ᵥ(x-y))=0 := by
    rw [input_polynomial_ofFn]
    have hz : (fun j : Fin (q+1) => (V*ᵥ(x-y)) (Fin.natAdd p j))=0 := by
      ext j
      have he := congrFun hxy j
      simp only [Matrix.mulVec_sub,Pi.sub_apply]
      exact sub_eq_zero.mpr he
    rw [hz]
    exact map_zero (Polynomial.ofFn (q+1))
  have hz := kernel_input_zero_implies_zero p q truth (V*ᵥ(x-y)) hB (hker (x-y)) hI
  have hxy0 : x-y=0 := hV (by simpa only [Matrix.mulVec_zero] using hz)
  exact sub_eq_zero.mp hxy0

theorem kernel_input_gram_positive (p q m : ℕ) (truth : Vec (p+(q+1)))
    (hB : impulseInputPolynomial p q truth≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (hV : Function.Injective (fun x : Vec m => V*ᵥx))
    (hker : ∀ x : Vec m,actualKernelNumerator p q truth (V*ᵥx)=0) :
    (GramCov.referenceGram (fun j : Fin (q+1) => fun i : Fin m => V (Fin.natAdd p j) i)).PosDef := by
  have hpos := GramCov.reference_gram_positive (fun j : Fin (q+1) => fun i : Fin m => V (Fin.natAdd p j) i)
  refine ⟨hpos.1,?_⟩
  intro x hx
  simp only [star_trivial,GramCov.reference_gram_quadratic]
  have hnon : 0≤∑ j : Fin (q+1),((fun i : Fin m => V (Fin.natAdd p j) i) ⬝ᵥx)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_contra h
  have hz := le_antisymm (le_of_not_gt h) hnon
  have hall : ∀ j : Fin (q+1),(fun i : Fin m => V (Fin.natAdd p j) i) ⬝ᵥx=0 := by
    intro j
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz j (Finset.mem_univ j))
  apply hx
  apply kernel_input_coefficient_injective p q m truth hB V hV hker
  ext j
  simpa only [Matrix.mulVec,dotProduct,Pi.zero_apply,mul_zero,Finset.sum_const_zero] using hall j

end Paper002.Moment.BurstWindow
