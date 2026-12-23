import Paper.BurstSourceState
import Paper.BurstKernelFinite
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.RecordMeasure GramCov.SourceWeak

abbrev KernelBoundaryIndex (p q m : ℕ) (truth : Vec (p+(q+1)))
    (V : Matrix (Fin (p+(q+1))) (Fin m) ℝ) :=
    Σ i : Fin m, Fin (-impulseInputPolynomial p q (fun j=>V j i)).natDegree ⊕
      Fin (impulseInputPolynomial p q truth).natDegree

noncomputable def actualKernelBoundaryState (p q m : ℕ) (truth : Vec (p+(q+1)))
    (V : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (s₀ : ClosedState p q) (r w : ℕ → ℝ)
    (N : ℕ) : KernelBoundaryIndex p q m truth V → ℝ :=
  fun j=>boundaryState (-(impulseInputPolynomial p q (fun a=>V a j.1)))
    (impulseInputPolynomial p q truth) (actualNoiseSignal w)
    (causalSignal (fun n=>closedTrajectory p q truth s₀ r w n ⬝ᵥ(fun a=>V a j.1))) (N:ℤ) j.2

-- latex/main.tex:291-296,325-329,977-979. Actual input/output lags of each kernel filter retain its real history.
theorem actual_kernel_boundary_state_prefix_bound (p q m : ℕ) (truth : Vec (p+(q+1)))
    (V : Matrix (Fin (p+(q+1))) (Fin m) ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ),
      (impulseInputPolynomial p q truth).natDegree≤N →
      (∀ i : Fin m,(impulseInputPolynomial p q (fun a=>V a i)).natDegree≤N) →
      ∀ A : ℝ,0≤A → (∀ j<N,coordinateSquare (closedTrajectory p q truth s₀ r w j)≤A) →
      (∀ j<N,w j^2≤A) →
      ‖WithLp.toLp 2 (actualKernelBoundaryState p q m truth V s₀ r w N)‖^2≤C*A := by
  classical
  let K:=1+∑ i : Fin m,coordinateSquare (fun a=>V a i)
  have hK : 1≤K := by
    have hh : 0≤∑ i : Fin m,coordinateSquare (fun a=>V a i):=
      Finset.sum_nonneg (fun i hi=>Finset.sum_nonneg (fun a ha=>sq_nonneg _))
    dsimp only [K]
    linarith
  refine ⟨1+(Fintype.card (KernelBoundaryIndex p q m truth V):ℝ)*K,by positivity,?_⟩
  intro s₀ r w N hB hP A hA hφ hw
  have hv (i : Fin m) : coordinateSquare (fun a=>V a i)≤K := by
    have hh : coordinateSquare (fun a=>V a i)≤∑ j : Fin m,coordinateSquare (fun a=>V a j) :=
      Finset.single_le_sum (fun j _=>show 0≤coordinateSquare (fun a=>V a j) from Finset.sum_nonneg (fun a _=>sq_nonneg _)) (Finset.mem_univ i)
    dsimp only [K]
    linarith
  have hcoord (j : KernelBoundaryIndex p q m truth V) :
      (actualKernelBoundaryState p q m truth V s₀ r w N j)^2≤K*A := by
    rcases j with ⟨i,j⟩
    cases j with
    | inl j=>
      have hj : j.val<N := lt_of_lt_of_le (by simpa only [Polynomial.natDegree_neg] using j.isLt) (hP i)
      have hh:=hw (N-j.val-1) (by omega)
      have he : (N:ℤ)-(j.val:ℤ)-1=((N-j.val-1:ℕ):ℤ) := by omega
      change (actualNoiseSignal w ((N:ℤ)-(j.val:ℤ)-1))^2≤_
      rw [he]
      exact hh.trans (by nlinarith only [mul_nonneg hA (sub_nonneg.mpr hK)])
    | inr j=>
      have hj : j.val<N := lt_of_lt_of_le j.isLt hB
      have he : (N:ℤ)-(j.val:ℤ)-1=((N-j.val-1:ℕ):ℤ) := by omega
      change (causalSignal (fun n=>closedTrajectory p q truth s₀ r w n ⬝ᵥ(fun a=>V a i))
        ((N:ℤ)-(j.val:ℤ)-1))^2≤_
      rw [he]
      simp only [causalSignal,Int.natCast_nonneg,if_true,Int.toNat_natCast]
      have hc : (closedTrajectory p q truth s₀ r w (N-j.val-1) ⬝ᵥ(fun a=>V a i))^2≤
        coordinateSquare (closedTrajectory p q truth s₀ r w (N-j.val-1))*coordinateSquare (fun a=>V a i) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      have hV0 : 0≤coordinateSquare (fun a=>V a i):=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
      exact hc.trans ((mul_le_mul_of_nonneg_right (hφ (N-j.val-1) (by omega)) hV0).trans
        (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hv i) hA))
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ j : KernelBoundaryIndex p q m truth V,‖actualKernelBoundaryState p q m truth V s₀ r w N j‖^2)≤_
  have hs : (∑ j : KernelBoundaryIndex p q m truth V,‖actualKernelBoundaryState p q m truth V s₀ r w N j‖^2)≤
      (Fintype.card (KernelBoundaryIndex p q m truth V):ℝ)*(K*A) := by
    calc
      _≤∑ _j : KernelBoundaryIndex p q m truth V,K*A:=Finset.sum_le_sum (fun j _=>by
        simpa only [Real.norm_eq_abs,sq_abs] using hcoord j)
      _=_:=by simp
  nlinarith only [hs,hA]

end Paper002.Moment.BurstWindow
