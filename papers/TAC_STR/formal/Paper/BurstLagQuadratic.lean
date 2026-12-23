import Paper.BurstKernelWindowInformation
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak GramCov.RecordMeasure

-- latex/main.tex:1006-1011, C.3. Entrywise martingale bounds control the actual finite lag noise Gram.
theorem forward_noise_gram_quadratic_lower (d t : ℕ) (w : ℕ → ℝ) (v ε R : ℝ)
    (hε : 0≤ε) (hR : 0≤R)
    (he : ∀ i j : Fin d,|((∑ n∈Finset.range t,w (n+i.val)*w (n+j.val))-
      (if i=j then v*(t:ℝ) else 0))|≤ε*(t:ℝ)+R) :
    ∀ z : Vec d,((v-(d:ℝ)*ε)*(t:ℝ)-(d:ℝ)*R)*‖WithLp.toLp 2 z‖^2≤
      ∑ n∈Finset.range t,(∑ j : Fin d,z j*w (n+j.val))^2 := by
  classical
  let A:=GramCov.referenceGram (fun n : Fin t=>fun j : Fin d=>w (n.val+j.val))
  let E:Mat d:=(v*(t:ℝ)) • (1:Mat d)-A
  have hAij (i j : Fin d) : A i j=∑ n∈Finset.range t,w (n+i.val)*w (n+j.val):=by
    simp only [A,GramCov.referenceGram,Matrix.sum_apply,Matrix.vecMulVec_apply]
    exact Fin.sum_univ_eq_sum_range (fun n : ℕ=>w (n+i.val)*w (n+j.val)) t
  have hentry (i j : Fin d) : |E i j|≤ε*(t:ℝ)+R:=by
    dsimp only [E]
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,hAij]
    by_cases hij : i=j
    · simpa only [hij,if_true,mul_one,abs_sub_comm] using he i j
    · simpa only [hij,if_false,mul_zero,abs_sub_comm] using he i j
  have hop:=GramCov.real_operator_norm_of_entries E (ε*(t:ℝ)+R) (by positivity) hentry
  have hsqrt : Real.sqrt ((d:ℝ)*(d:ℝ))=(d:ℝ):=by rw [←pow_two,Real.sqrt_sq (Nat.cast_nonneg d)]
  rw [hsqrt] at hop
  intro z
  have hi:=GramCov.euclidean_inner_operator_bound E ((d:ℝ)*(ε*(t:ℝ)+R)) hop (WithLp.toLp 2 z)
  rw [GramCov.euclidean_inner_action] at hi
  dsimp only [E] at hi
  rw [Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul] at hi
  have hnorm : z ⬝ᵥz=‖WithLp.toLp 2 z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ i : Fin d,z i*z i)=∑ i : Fin d,‖z i‖^2
    simp only [Real.norm_eq_abs,sq_abs]
    simp only [pow_two]
  rw [hnorm] at hi
  have hqa : z ⬝ᵥ(A*ᵥz)=∑ n∈Finset.range t,(∑ j : Fin d,z j*w (n+j.val))^2:=by
    dsimp only [A]
    rw [GramCov.reference_gram_quadratic]
    have hr (n : Fin t) : (fun j : Fin d=>w (n.val+j.val)) ⬝ᵥz=∑ j : Fin d,z j*w (n.val+j.val):=by rw [dotProduct_comm];rfl
    simp_rw [hr]
    exact Fin.sum_univ_eq_sum_range (fun n : ℕ=>(∑ j : Fin d,z j*w (n+j.val))^2) t
  rw [hqa] at hi
  nlinarith only [hi]
end Paper002.Moment.BurstWindow
