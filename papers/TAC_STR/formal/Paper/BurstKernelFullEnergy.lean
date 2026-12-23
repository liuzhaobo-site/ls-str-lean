import Paper.BurstKernelHomogeneous
import Paper.BurstKernelCoordinates
import Paper.BurstKernelFullState
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.RecordMeasure GramCov.SourceWeak

-- latex/main.tex:291-296, eq:kernelhom. The original finite history is retained for every N, including N<q.
theorem actual_full_kernel_homogeneous_prefix_energy (p q a : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ)
    (hker : ∀ i : Fin a,∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(fun b=>V b i)=0) :
    ∃ C : ℝ,0<C ∧ ∀ (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ),
      (∀ n : ℕ,w (N+n)=0) → ∀ t : ℕ,
      (∑ n∈Finset.range t,‖WithLp.toLp 2 (Vᵀ*ᵥclosedTrajectory p q truth s₀ r w (N+n))‖^2)≤
        C*‖WithLp.toLp 2 (actualFullKernelState p q a truth V s₀ r w N)‖^2 := by
  classical
  choose C hC hbound using fun i : Fin a=>rational_homogeneous_boundary_energy
    (-(impulseInputPolynomial p q (fun b=>V b i))) (impulseInputPolynomial p q truth) hmin
  let K:=1+∑ i : Fin a,C i
  have hK : 0<K:=by
    have hs : 0≤∑ i : Fin a,C i:=Finset.sum_nonneg (fun i hi=>(hC i).le)
    dsimp [K]
    linarith
  refine ⟨K,hK,?_⟩
  intro s₀ r w N hw t
  let S:=fun i : Fin a=>boundaryState (-(impulseInputPolynomial p q (fun b=>V b i)))
    (impulseInputPolynomial p q truth) (actualNoiseSignal w+observedPlantResidual p q truth s₀ r w)
    (observedKernelResponse p q truth (fun b=>V b i) s₀ r w) (N:ℤ)
  have hrow (i : Fin a) : (∑ n∈Finset.range t,
      (closedTrajectory p q truth s₀ r w (N+n) ⬝ᵥ(fun b=>V b i))^2)≤C i*‖WithLp.toLp 2 (S i)‖^2 := by
    have hz (n : ℕ) : (actualNoiseSignal w+observedPlantResidual p q truth s₀ r w) ((N:ℤ)+(n:ℤ))=0 := by
      rw [←Nat.cast_add]
      simp only [Pi.add_apply,observed_residual_zero_nonnegative,add_zero]
      exact hw n
    have heq (n : ℕ) : polynomialFilter (impulseInputPolynomial p q truth)
        (observedKernelResponse p q truth (fun b=>V b i) s₀ r w) ((N:ℤ)+(n:ℤ))=
        polynomialFilter (-(impulseInputPolynomial p q (fun b=>V b i)))
          (actualNoiseSignal w+observedPlantResidual p q truth s₀ r w) ((N:ℤ)+(n:ℤ)) :=
      congrFun (observed_kernel_filter_identity p q truth (fun b=>V b i) (hker i) s₀ r w) _
    have hh:=hbound i (actualNoiseSignal w+observedPlantResidual p q truth s₀ r w)
      (observedKernelResponse p q truth (fun b=>V b i) s₀ r w) (N:ℤ) hz heq t
    simpa only [←Nat.cast_add,observedKernelResponse,←observed_projection_filter_pairing,S] using hh
  have hχ : ‖WithLp.toLp 2 (actualFullKernelState p q a truth V s₀ r w N)‖^2=
      ∑ i : Fin a,‖WithLp.toLp 2 (S i)‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_sigma]
    rfl
  have hsplit : (∑ n∈Finset.range t,‖WithLp.toLp 2 (Vᵀ*ᵥclosedTrajectory p q truth s₀ r w (N+n))‖^2)=
      ∑ i : Fin a,∑ n∈Finset.range t,(closedTrajectory p q truth s₀ r w (N+n) ⬝ᵥ(fun b=>V b i))^2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro n hn
    change ‖(Vᵀ*ᵥclosedTrajectory p q truth s₀ r w (N+n)) i‖^2=_
    rw [Real.norm_eq_abs,sq_abs]
    congr 1
    exact dotProduct_comm _ _
  rw [hsplit,hχ,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hCi : C i≤K := by
    have hh : C i≤∑ j : Fin a,C j:=Finset.single_le_sum (fun j _=>(hC j).le) (Finset.mem_univ i)
    dsimp only [K]
    linarith
  exact (hrow i).trans (mul_le_mul_of_nonneg_right hCi (sq_nonneg _))

theorem actual_full_kernel_homogeneous_energy (p q a : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ)
    (hker : ∀ i : Fin a,∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(fun b=>V b i)=0) :
    ∃ C : ℝ,0<C ∧ ∀ (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ),
      (∀ n : ℕ,w (N+n)=0) →
      Summable (fun n : ℕ=>‖WithLp.toLp 2 (Vᵀ*ᵥclosedTrajectory p q truth s₀ r w (N+n))‖^2) ∧
      (∑' n : ℕ,‖WithLp.toLp 2 (Vᵀ*ᵥclosedTrajectory p q truth s₀ r w (N+n))‖^2)≤
        C*‖WithLp.toLp 2 (actualFullKernelState p q a truth V s₀ r w N)‖^2 := by
  obtain ⟨C,hC,hbound⟩:=actual_full_kernel_homogeneous_prefix_energy p q a truth hmin V hker
  refine ⟨C,hC,?_⟩
  intro s₀ r w N hw
  have hb:=hbound s₀ r w N hw
  have hs:=summable_of_sum_range_le (fun n=>sq_nonneg ‖WithLp.toLp 2 (Vᵀ*ᵥclosedTrajectory p q truth s₀ r w (N+n))‖) hb
  exact ⟨hs,hs.tsum_le_of_sum_range_le hb⟩

end Paper002.Moment.BurstWindow
