import Paper.BurstKernelFinite
import Paper.BurstNoiseGram
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.SourceWeak

theorem shifted_square_sum_le (f : ℕ → ℝ) (a N q : ℕ) (ha : a≤q) :
    (∑ n∈Finset.range N,f (n+a)^2)≤∑ n∈Finset.range (N+q),f n^2 := by
  have hbase : (∑ n∈Finset.range N,f (n+a)^2)≤∑ n∈Finset.range (N+a),f n^2 := by
    rw [Nat.add_comm N a,Finset.sum_range_add]
    have hp : 0≤∑ n∈Finset.range a,f n^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    simpa only [Nat.add_comm] using le_add_of_nonneg_left (a:=∑ n∈Finset.range N,f (a+n)^2) hp
  exact hbase.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun _ _ _ => sq_nonneg _))

theorem finite_filter_energy_upper (q N : ℕ) (b : Fin (q+1) → ℝ) (f : ℕ → ℝ) :
    (∑ n∈Finset.range N,(∑ j : Fin (q+1),b j*f (n+q-j.val))^2)≤
      ((q:ℝ)+1)*(∑ j : Fin (q+1),b j^2)*(∑ n∈Finset.range (N+q),f n^2) := by
  have hB : 0≤∑ j : Fin (q+1),b j^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _≤∑ n∈Finset.range N,(∑ j : Fin (q+1),b j^2)*(∑ j : Fin (q+1),f (n+q-j.val)^2) := by
      apply Finset.sum_le_sum
      intro n hn
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun j => f (n+q-j.val))
    _=(∑ j : Fin (q+1),b j^2)*(∑ j : Fin (q+1),∑ n∈Finset.range N,f (n+q-j.val)^2) := by
      rw [←Finset.mul_sum,Finset.sum_comm]
    _≤(∑ j : Fin (q+1),b j^2)*(∑ _j : Fin (q+1),∑ n∈Finset.range (N+q),f n^2) := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply Finset.sum_le_sum
      intro j hj
      have he : (fun n => f (n+q-j.val)^2)=(fun n => f (n+(q-j.val))^2) := by
        funext n
        have hjq := j.isLt
        congr 2 <;> omega
      rw [he]
      exact shifted_square_sum_le f (q-j.val) N q (by omega)
    _=_ := by simp;ring

theorem actual_kernel_filter_energy_upper (p q : ℕ) (truth v : Vec (p+(q+1)))
    (hker : ∀ j<p+(q+1),actualInputImpulse p q truth j ⬝ᵥv=0)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    (∑ n∈Finset.range N,(∑ j : Fin (q+1),v (Fin.natAdd p j)*w (n+q-j.val))^2)≤
      ((q:ℝ)+1)*(∑ j : Fin (q+1),truth (Fin.natAdd p j)^2)*
      (∑ n∈Finset.range (N+q),(closedTrajectory p q truth s₀ r w n ⬝ᵥv)^2) := by
  have hb := finite_filter_energy_upper q N (fun j => truth (Fin.natAdd p j))
    (fun n => closedTrajectory p q truth s₀ r w n ⬝ᵥv)
  simp_rw [actual_kernel_finite_filter p q truth v hker s₀ r w,neg_sq] at hb
  exact hb

end Paper002.Moment.BurstWindow
