import Paper.BurstKernelFullClaim
import Paper.BurstRecordStateBound
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure

-- latex/main.tex:282-296,995-1001. This estimate uses only past innovations and the finite original initial tail.
theorem l1_response_bounded_tail_prefix (g f w h : ℕ → ℝ)
    (hg : Summable (fun j : ℕ=>|g j|)) (H : ℝ) (hH : 0≤H)
    (hh : ∀ n,|h n|≤H)
    (hf : ∀ n,f n=(∑ j∈Finset.range (n+1),g j*w (n-j))+h n) :
    ∃ C : ℝ,0<C ∧ ∀ (N : ℕ) (A : ℝ),1≤A → (∀ j<N,w j^2≤A) →
      ∀ n<N,f n^2≤C*A := by
  let G:=∑' j : ℕ,|g j|
  have hG : 0≤G:=tsum_nonneg (fun j=>abs_nonneg _)
  refine ⟨2*G^2+2*H^2+1,by positivity,?_⟩
  intro N A hA hw n hn
  have hA0 : 0≤A:=by linarith
  have hwabs (j : ℕ) (hj : j≤n) : |w (n-j)|≤Real.sqrt A:=
    (Real.le_sqrt (abs_nonneg _) hA0).2 (by simpa only [sq_abs] using hw (n-j) (by omega))
  have hs : |∑ j∈Finset.range (n+1),g j*w (n-j)|≤Real.sqrt A*G := by
    calc
      _≤∑ j∈Finset.range (n+1),|g j*w (n-j)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ j∈Finset.range (n+1),Real.sqrt A*|g j|:=by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul,mul_comm (Real.sqrt A)]
        exact mul_le_mul_of_nonneg_left (hwabs j (by have hh:=Finset.mem_range.mp hj;omega)) (abs_nonneg _)
      _=Real.sqrt A*(∑ j∈Finset.range (n+1),|g j|):=(Finset.mul_sum _ _ _).symm
      _≤_:=mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ (fun j hj=>abs_nonneg _)) (Real.sqrt_nonneg A)
  have hab : |f n|≤Real.sqrt A*G+H:=by rw [hf n];exact (abs_add_le _ _).trans (add_le_add hs (hh n))
  have hs2 : (Real.sqrt A*G)^2=A*G^2:=by rw [mul_pow,Real.sq_sqrt hA0]
  have hsum : (Real.sqrt A*G+H)^2≤2*(Real.sqrt A*G)^2+2*H^2:=by nlinarith [sq_nonneg (Real.sqrt A*G-H)]
  have hf2:=pow_le_pow_left₀ (abs_nonneg _) hab 2
  rw [sq_abs] at hf2
  rw [hs2] at hsum
  have hHA : H^2≤H^2*A:=by nlinarith [sq_nonneg H]
  nlinarith

theorem actual_kernel_response_noise_prefix (p q a : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ)
    (hker : ∀ i : Fin a,∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(fun b=>V b i)=0)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) :
    ∃ C : Fin a → ℝ,(∀ i,0<C i) ∧ ∀ (N : ℕ) (A : ℝ),1≤A → (∀ j<N,w j^2≤A) →
      ∀ i : Fin a,∀ n<N,(closedTrajectory p q truth s₀ r w n ⬝ᵥ(fun b=>V b i))^2≤C i*A := by
  have hb (i : Fin a) : ∃ C : ℝ,0<C ∧ ∀ (N : ℕ) (A : ℝ),1≤A → (∀ j<N,w j^2≤A) →
      ∀ n<N,(closedTrajectory p q truth s₀ r w n ⬝ᵥ(fun b=>V b i))^2≤C*A := by
    obtain ⟨g,hg0,hgs,hgeom,hseries,hrep⟩:=actual_kernel_noise_representation p q truth (fun b=>V b i) hmin (hker i)
    obtain ⟨h,ρ,H,hρ,hρ1,hH,hh,hf⟩:=hrep s₀ r w
    have hh' (n : ℕ) : |h n|≤H:=(hh n).trans (mul_le_of_le_one_right hH (pow_le_one₀ hρ.le hρ1.le))
    exact l1_response_bounded_tail_prefix g (fun n=>closedTrajectory p q truth s₀ r w n ⬝ᵥ(fun b=>V b i)) w h hgs H hH hh' hf
  choose C hC hb using hb
  exact ⟨C,hC,fun N A hA hw i=>hb i N A hA hw⟩

theorem actual_full_kernel_state_noise_prefix (p q a : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z (impulseInputPolynomial p q truth)≠0)
    (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ)
    (hker : ∀ i : Fin a,∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥ(fun b=>V b i)=0)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ (N : ℕ),q≤N → ∀ A : ℝ,1≤A → (∀ j<N,w j^2≤A) →
      ‖WithLp.toLp 2 (actualFullKernelState p q a truth V s₀ r w N)‖^2≤C*A := by
  classical
  obtain ⟨Ci,hCi,hf⟩:=actual_kernel_response_noise_prefix p q a truth hmin V hker s₀ r w
  let K:=1+∑ i : Fin a,Ci i
  have hK : 1≤K:=by have hs:=Finset.sum_nonneg (fun i (_ : i∈Finset.univ)=>(hCi i).le);dsimp only [K];linarith
  have hdeg (v : Vec (p+(q+1))) : (impulseInputPolynomial p q v).natDegree≤q:=by
    rw [input_polynomial_ofFn]
    have hh:=Polynomial.ofFn_natDegree_lt (show 1≤q+1 by omega) (fun j : Fin (q+1)=>v (Fin.natAdd p j))
    omega
  refine ⟨1+(Fintype.card (KernelBoundaryIndex p q a truth V):ℝ)*K,by positivity,?_⟩
  intro N hN A hA hw
  have hA0 : 0≤A:=by linarith
  rw [actual_full_kernel_state_late p q a truth V s₀ r w N hN,EuclideanSpace.norm_sq_eq]
  change (∑ j : KernelBoundaryIndex p q a truth V,‖actualKernelBoundaryState p q a truth V s₀ r w N j‖^2)≤_
  have hcoord (j : KernelBoundaryIndex p q a truth V) : (actualKernelBoundaryState p q a truth V s₀ r w N j)^2≤K*A:=by
    rcases j with ⟨i,j⟩
    cases j with
    | inl j=>
      have hd : j.val<q:=lt_of_lt_of_le (by simpa only [Polynomial.natDegree_neg] using j.isLt) (hdeg (fun b=>V b i))
      have he : (N:ℤ)-(j.val:ℤ)-1=((N-j.val-1:ℕ):ℤ):=by omega
      change (actualNoiseSignal w ((N:ℤ)-(j.val:ℤ)-1))^2≤_
      rw [he]
      exact (hw _ (by omega)).trans (by nlinarith only [mul_nonneg hA0 (sub_nonneg.mpr hK)])
    | inr j=>
      have hd : j.val<q:=lt_of_lt_of_le j.isLt (hdeg truth)
      have he : (N:ℤ)-(j.val:ℤ)-1=((N-j.val-1:ℕ):ℤ):=by omega
      change (causalSignal (fun n=>closedTrajectory p q truth s₀ r w n ⬝ᵥ(fun b=>V b i)) ((N:ℤ)-(j.val:ℤ)-1))^2≤_
      rw [he]
      simp only [causalSignal,Int.natCast_nonneg,if_true,Int.toNat_natCast]
      have hCiK : Ci i≤K:=by
        have hh:=Finset.single_le_sum (fun j (_ : j∈Finset.univ)=>(hCi j).le) (Finset.mem_univ i)
        dsimp only [K]
        linarith
      exact (hf N A hA hw i _ (by omega)).trans (mul_le_mul_of_nonneg_right hCiK hA0)
  have hs : (∑ j : KernelBoundaryIndex p q a truth V,‖actualKernelBoundaryState p q a truth V s₀ r w N j‖^2)≤
      (Fintype.card (KernelBoundaryIndex p q a truth V):ℝ)*(K*A):=by
    calc
      _≤∑ _j : KernelBoundaryIndex p q a truth V,K*A:=Finset.sum_le_sum (fun j _=>by simpa only [Real.norm_eq_abs,sq_abs] using hcoord j)
      _=_:=by simp
  nlinarith only [hs,hA0]
end Paper002.Moment.BurstWindow
