import TAC.FirNew
import TAC.HistoryDirection
import Paper.FrozenSignal
import Paper.GrowthState
namespace TAC.FirNew
open Paper002 Matrix GramCov.SourceWeak GramCov.FrozenTracking GramCov.GrowthState
set_option maxHeartbeats 1200000
variable (q : ℕ) (θ : Vec (0+(q+1))) (s : ClosedState 0 q) (r w : ℕ → ℝ)

-- main.tex 288–300, 637–645. The ideal run has the same histories.
theorem ideal_fixed (hg : θ (Fin.natAdd 0 0) ≠ 0) (n : ℕ) :
    let u : ClosedState 0 q := ((θ,s.1.2),s.2)
    (closedRun 0 q θ u r 0 n).1.1 = θ ∧ closedResidual 0 q θ u r 0 n = 0 := by
  intro u
  have he (j) : (closedRun 0 q θ u r 0 j).1.1 = θ := by
    induction j with
    | zero => rfl
    | succ j ih => simp [closedRun,closedStep,update,ih]
  refine ⟨he n,sub_eq_zero.mpr ?_⟩
  have h := closed_ce 0 q (closedRun 0 q θ u r 0 n) (r n) (by rwa [closedGain,he])
  rw [he] at h
  exact h

-- main.tex 637–645. Project first, then commute the two lag filters.
theorem physical_filter (hg : θ (Fin.natAdd 0 0) ≠ 0) (a : Vec (0+(q+1))) (n : ℕ) :
    let u : ClosedState 0 q := ((θ,s.1.2),s.2)
    let D := fun j => closedTrajectory 0 q θ s r w j - closedTrajectory 0 q θ u r 0 j
    let B := Polynomial.ofFn (q+1) (trueInputCoefficients 0 q θ)
    PowerSeries.coeff n ((B : PowerSeries ℝ)*PowerSeries.mk (fun t => a ⬝ᵥ D t)) =
      a ⬝ᵥ (fun i => if i.val ≤ n then closedResidual 0 q θ s r w (n-i.val) else 0) := by
  intro u D B
  let f := extendZero (fun t => a ⬝ᵥ D t)
  have hf : ∀ j < 0, f j = 0 := fun _ hj => if_pos hj
  have he := zero_prehistory_filter_series B f hf n
  have hn (j : ℕ) : f j = a ⬝ᵥ D j := by simp [f,extendZero]
  simp_rw [hn] at he
  rw [← he,polynomial_filter_ofFn]
  let Y := fun i => past q θ s r w n i - past q θ u r 0 n i
  have hy (i : Fin (0+(q+1))) :
      Y i = if i.val ≤ n then D (n-i.val) else 0 := by
    split
    · next h => unfold Y; rw [past_row _ _ _ _ _ _ _ h,past_row _ _ _ _ _ _ _ h]
    · next h =>
      ext j
      simp only [Y,Pi.sub_apply,past,closed_input_history,closedControl,if_neg
        (show ¬ (0:ℤ) ≤ ↑(n+1) - 1 - ↑(i.val+j.val) by omega),u,sub_self,Pi.zero_apply]
  have hs (i j) : Y i j = Y j i := by simp [Y,past,Nat.add_comm]
  have ha (i : Fin (q+1)) : f ((n:ℤ)-i.val) = a ⬝ᵥ Y (Fin.natAdd 0 i) := by
    rw [hy]
    rw [show (Fin.natAdd 0 i).val = i.val from Nat.zero_add _]
    split
    · next h => rw [show (n:ℤ)-i.val = ↑(n-i.val) by omega,hn]
    · next h => rw [hf _ (by omega),dotProduct_zero]
  simp_rw [ha,trueInputCoefficients]
  have ht := Fin.sum_univ_add (fun i : Fin (0+(q+1)) => θ i * (a ⬝ᵥ Y i))
  simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_add] at ht
  rw [← ht]
  simp only [dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : Y i ⬝ᵥ θ = if i.val ≤ n then closedResidual 0 q θ s r w (n-i.val) else 0 := by
    rw [hy]
    split
    · next h =>
      have hi : closedResidual 0 q θ u r 0 (n-i.val) = 0 := (ideal_fixed q θ s r hg _).2
      unfold closedResidual at *
      simp only [D,sub_dotProduct,sub_eq_zero.mp hi]
    · simp
  rw [← hx,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [hs k i]; ring

-- main.tex 637–657. Exact projected estimate, including both history contributions.
theorem physical_bound (hg : θ (Fin.natAdd 0 0) ≠ 0) (a : Vec (0+(q+1))) (n : ℕ)
    (hd : ∀ j ≤ n, closedGain 0 q (closedRun 0 q θ s r w j) ≠ 0)
    (δ W R : ℝ) (hδ : 0 ≤ δ) :
    let u : ClosedState 0 q := ((θ,s.1.2),s.2)
    let D := fun j => closedTrajectory 0 q θ s r w j - closedTrajectory 0 q θ u r 0 j
    let B := Polynomial.ofFn (q+1) (trueInputCoefficients 0 q θ)
    let e := fun j => (closedRun 0 q θ s r w j).1.1 - θ
    let Y := past q θ s r w n
    (∀ k, |e n k| ≤ δ) →
    (∀ k, |a ⬝ᵥ Y k| ≤ W) →
    (∀ k, k.val ≤ n → |a k * ((e n - e (n-k.val)) ⬝ᵥ Y k)| ≤ R) →
    (∀ k, n < k.val → |a k * (e n ⬝ᵥ Y k)| ≤ R) →
    |PowerSeries.coeff n ((B : PowerSeries ℝ)*PowerSeries.mk (fun t => a ⬝ᵥ D t))| ≤
      (0+(q+1):ℕ)*(δ*W+R) := by
  intro u D B e Y he hy hp hn
  rw [physical_filter q θ s r w hg a n]
  apply projected_bound (closedTrajectory 0 q θ s r w) a (e n) n Y
    (fun i j => by simp [Y,past,Nat.add_comm]) (past_row q θ s r w n) _ _ δ W R
    (firfiltered q θ s r w n hd) he hδ hy
  intro k
  split
  · exact hp k ‹_›
  · exact hn k (by omega)
end TAC.FirNew
