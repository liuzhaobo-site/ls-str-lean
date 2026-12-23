import Paper.BurstFirRatio
import Mathlib.LinearAlgebra.Matrix.Spectrum
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow

theorem actual_fir_kernel_zero (q : ℕ) (truth v : Vec (0+(q+1)))
    (hk : actualKernelNumerator 0 q truth v=0) : v=0 := by
  have ho (z : Vec (0+(q+1))) : impulseOutputPolynomial 0 q z=0 := by
    rw [output_polynomial_ofFn]
    simp
  have hi : impulseInputPolynomial 0 q v=0 := by
    simpa only [actualKernelNumerator,ho,sub_zero,one_mul,mul_zero,add_zero] using hk
  rw [input_polynomial_ofFn] at hi
  have hz : (fun j : Fin (q+1)=>v (Fin.natAdd 0 j))=0:=Polynomial.injective_ofFn (q+1) (by simpa using hi)
  ext j
  induction j using Fin.addCases with
  | left i=>exact Fin.elim0 i
  | right i=>exact congrFun hz i

theorem actual_fir_pulled_projection_identity (q m : ℕ) (e : Fin m ≃ Fin (0+(q+1)))
    (truth : Vec (0+(q+1))) (Γ : Matrix (Fin (0+(q+1))) (Fin m) ℝ)
    (hΓ : Function.Injective (fun x : Vec m=>Γ*ᵥx)) :
    let Γs:=Matrix.reindex (Equiv.refl (Fin (0+(q+1)))) e Γ
    let G:=actualImpulseGram 0 q truth Γs (0+(q+1))
    let hG:=actual_impulse_gram_positive 0 q truth Γs (0+(q+1))
    Matrix.reindex e.symm e.symm (rangeProjection G hG)=(1:Mat m) := by
  dsimp only
  let Γs:=Matrix.reindex (Equiv.refl (Fin (0+(q+1)))) e Γ
  let G:=actualImpulseGram 0 q truth Γs (0+(q+1))
  let hG:=actual_impulse_gram_positive 0 q truth Γs (0+(q+1))
  let P : Mat m:=Matrix.reindex e.symm e.symm (rangeProjection G hG)
  have hPi : P*P=P:=(pulled_projection_properties e (rangeProjection G hG)
    (range_projection_symmetric G hG) (range_projection_idempotent G hG)).2
  have hk (v : Vec m) (hv : P*ᵥv=0) : v=0 := by
    have hn:actualKernelNumerator 0 q truth (Γ*ᵥv)=0:=
      (actual_rectangular_projection_kernel 0 q m e truth Γ v).mp hv
    have hz:=actual_fir_kernel_zero q truth (Γ*ᵥv) hn
    exact hΓ (by simpa only [Matrix.mulVec_zero] using hz)
  have hid (v : Vec m) : P*ᵥv=v := by
    have hz:P*ᵥ(v-P*ᵥv)=0:=by rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hPi,sub_self]
    exact (sub_eq_zero.mp (hk _ hz)).symm
  ext i j
  have hh:=congrFun (hid (Pi.single j (1:ℝ))) i
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply,Pi.single_apply,Matrix.one_apply] using hh

noncomputable def smallestEigenvalue {d : ℕ} (hd : 0<d) (A : Mat d) (hA : A.IsHermitian) : ℝ :=
  Finset.univ.inf' (show (Finset.univ : Finset (Fin d)).Nonempty from ⟨⟨0,hd⟩,Finset.mem_univ _⟩) hA.eigenvalues

theorem smallest_eigenvalue_quadratic_lower {d : ℕ} (hd : 0<d) (A : Mat d) (hA : A.IsHermitian) (L : ℝ)
    (hlower : ∀ v : Vec d,L*‖WithLp.toLp 2 v‖^2≤v ⬝ᵥ(A*ᵥv)) :
    L≤smallestEigenvalue hd A hA := by
  apply Finset.le_inf'
  intro i hi
  let u:=hA.eigenvectorBasis i
  have hn : ‖WithLp.toLp 2 (WithLp.ofLp u)‖=1 := by
    simpa only [WithLp.toLp_ofLp] using hA.eigenvectorBasis.norm_eq_one i
  have hdot : (WithLp.ofLp u) ⬝ᵥ(WithLp.ofLp u)=1 := by
    have hh:=coordinate_square_euclidean (WithLp.ofLp u)
    rw [hn] at hh
    simpa only [coordinateSquare,dotProduct,pow_two,one_pow,one_mul] using hh
  have hh:=hlower (WithLp.ofLp u)
  rw [hA.mulVec_eigenvectorBasis i,dotProduct_smul,hdot,smul_eq_mul,mul_one,hn,one_pow,mul_one] at hh
  exact hh


theorem actual_rectangular_information_hermitian (p q m : ℕ) (truth : Vec (p+(q+1)))
    (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (s₀ : ClosedState p q) (hS : s₀.1.2.PosDef)
    (r w : ℕ → ℝ) (N : ℕ) :
    (Γᵀ*(closedRun p q truth s₀ r w N).1.2*Γ).IsHermitian := by
  rw [closed_information]
  have hp:=(information_positive_all s₀.1.2 (closedTrajectory p q truth s₀ r w) hS N).posSemidef
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (hp.conjTranspose_mul_mul_same Γ).1

end Paper002.Moment.BurstWindow
