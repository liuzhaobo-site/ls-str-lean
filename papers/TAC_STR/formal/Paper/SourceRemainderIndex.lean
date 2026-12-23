import Paper.B2JointApplication
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Real Matrix Polynomial GramCov.RLS
open scoped BigOperators
namespace GramCov.SourceWeak

theorem nonnegative_delayed_prefix (b edge N : ℕ) (hbe : b≤edge) (f : ℕ→ℝ) (hf : ∀a,0≤f a) :
    (∑t∈Finset.Ico edge N,f (t-b))≤∑a∈Finset.range (N-b),f a := by
  have hs : Finset.Ico edge N⊆Finset.Ico b N:=by
    intro t ht
    exact Finset.mem_Ico.mpr ⟨hbe.trans (Finset.mem_Ico.mp ht).1,(Finset.mem_Ico.mp ht).2⟩
  have hh:=Finset.sum_le_sum_of_subset_of_nonneg hs (fun t ht htn=>hf (t-b))
  apply hh.trans_eq
  rw [Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Nat.add_sub_cancel_left]

theorem actual_remainder_pair_prefix (p q d edge N : ℕ) (hedge : p+q-1≤edge) (A B : ℝ[X])
    (T : Vec d →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ))) (e : ℕ→Vec d) (Y U R : Signal) :
    let ζ:=actualAnnihilatorRemainderPair p q d A B T e Y U R
    (∑t∈Finset.Ico edge N,((ζ t).2^2+∑i,(ζ t).1 i^2))≤
      ∑a∈Finset.range (N-(p+q-1)),actualJointRemainderEnergy p q d A B T e Y U R a := by
  dsimp only
  have hi (t : ℕ) (ht : t∈Finset.Ico edge N) :
      (actualAnnihilatorRemainderPair p q d A B T e Y U R t).2^2+
        (∑i,(actualAnnihilatorRemainderPair p q d A B T e Y U R t).1 i^2)=
      actualJointRemainderEnergy p q d A B T e Y U R (t-(p+q-1)) := by
    have ht' : p+q-1≤t:=hedge.trans (Finset.mem_Ico.mp ht).1
    have hh:=actual_remainder_pair_energy_window p q d A B T e Y U R (t-(p+q-1))
    simpa only [Nat.sub_add_cancel ht',add_comm] using hh
  rw [Finset.sum_congr rfl hi]
  exact nonnegative_delayed_prefix (p+q-1) edge N hedge _ (fun a=>by
    dsimp only [actualJointRemainderEnergy]
    exact add_nonneg (Finset.sum_nonneg (fun i hi=>sq_nonneg _)) (sq_nonneg _))
end GramCov.SourceWeak
