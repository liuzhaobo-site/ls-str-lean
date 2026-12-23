import Paper.NoiseRecursion
import Paper.EuclideanOperator
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
open Matrix Finset
open scoped BigOperators
namespace GramCov.StableEstimates

-- main.tex440–443: exact causal time-index exchange, including empty horizon.
theorem causal_triangle_sum {E : Type*} [AddCommMonoid E] (f : ℕ → ℕ → E) (t : ℕ) :
    (∑j∈range t,∑i∈range j,f (j-(i+1)) i)=
      ∑a∈range t,∑i∈range (t-(a+1)),f a i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he (a : ℕ) (ha : a∈range t) : t+1-(a+1)=(t-(a+1))+1 := by
      have := mem_range.mp ha
      omega
    have hmain : (∑a∈range (t+1),∑i∈range (t+1-(a+1)),f a i)=
        (∑a∈range t,∑i∈range (t-(a+1)),f a i)+(∑a∈range t,f a (t-(a+1))) := by
      rw [sum_range_succ]
      simp only [Nat.sub_self,range_zero,sum_empty,add_zero]
      calc
        _=∑a∈range t,((∑i∈range (t-(a+1)),f a i)+f a (t-(a+1))) := by
          apply sum_congr rfl
          intro a ha
          rw [he a ha,sum_range_succ]
        _=_ := sum_add_distrib
    rw [sum_range_succ,ih,hmain]
    congr 1
    have hr := sum_range_reflect (fun i=>f (t-(i+1)) i) t
    convert hr.symm using 1
    apply sum_congr rfl
    intro i hi
    have hit := mem_range.mp hi
    congr 1 <;> omega

theorem actual_cross_convolution {Ω : Type*} {b d : ℕ}
    (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (w : ℕ → Ω → ℝ) (v : ℕ → Ω → GramCov.RLS.Vec d) (t : ℕ) (ω : Ω) :
    (∑j∈range t,vecMulVec (GramCov.linearNoiseRun F c w j ω) (v j ω))=
      ∑a∈range t,vecMulVec ((F^a)*ᵥc)
        (∑i∈range (t-(a+1)),w i ω • v (i+a+1) ω) := by
  ext r s
  simp only [Matrix.sum_apply,Matrix.vecMulVec_apply]
  simp_rw [GramCov.linear_noise_prefix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  have hh:=causal_triangle_sum
    (fun a i=>w i ω*((F^a)*ᵥc) r*v (i+a+1) ω s) t
  convert hh using 1
  · apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro i hi
    have hij := mem_range.mp hi
    congr 1
    congr 1
    omega
  · apply sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    ring

end GramCov.StableEstimates
