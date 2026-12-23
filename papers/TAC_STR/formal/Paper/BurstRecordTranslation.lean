import Paper.BurstKernelEndpoint
import Paper.RecordStateEnergy
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Real Matrix Polynomial PowerSeries Paper002
open scoped BigOperators
namespace GramCov.RecordMeasure

-- latex/main.tex:325-329,1034-1055. A restart translates the original record start; it never replaces it with -k anew.
theorem preserved_response_time_shift (q : ℤ → ℝ) (c : ℕ → ℝ) (start N t : ℤ) :
    preservedResponse (start-N) (fun s=>q (N+s)) c t=preservedResponse start q c (N+t) := by
  classical
  unfold preservedResponse
  apply Finset.sum_bij (fun l (_ : l∈Finset.Ico (start-N) (t+1))=>N+l)
  · intro l hl
    simp only [Finset.mem_Ico] at hl ⊢
    omega
  · intro l hl r hr he
    omega
  · intro l hl
    refine ⟨l-N,?_,by omega⟩
    simp only [Finset.mem_Ico] at hl ⊢
    omega
  · intro l hl
    congr 2
    omega

theorem actual_record_state_time_shift {m : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X]) (k : ℕ)
    (q : ℤ → ℝ) (c : Fin m → ℕ → ℝ) (start N t : ℤ) :
    actualRecordState P B k (start-N) t (fun s=>q (N+s)) c=
      actualRecordState P B k start (N+t) q c := by
  have hh : (fun s : ℤ=>if start-N≤s then q (N+s) else 0)=
      fun s=> (if start≤N+s then q (N+s) else 0):=by
    funext s
    by_cases hs : start-N≤s
    · rw [if_pos hs,if_pos (by omega)]
    · rw [if_neg hs,if_neg (by omega)]
  have hy (i : Fin m) : preservedResponse (start-N) (fun s=>q (N+s)) (c i)=
      fun s=>preservedResponse start q (c i) (N+s):=by
    funext s
    exact preserved_response_time_shift q (c i) start N s
  ext j
  cases j with
  | inl i=>
    change (if start-N≤t-(i.val:ℤ)-1 then q (N+(t-(i.val:ℤ)-1)) else 0)=
      (if start≤(N+t)-(i.val:ℤ)-1 then q ((N+t)-(i.val:ℤ)-1) else 0)
    have he : N+(t-(i.val:ℤ)-1)=(N+t)-(i.val:ℤ)-1:=by ring
    rw [he]
    by_cases hs : start-N≤t-(i.val:ℤ)-1
    · rw [if_pos hs,if_pos (by omega)]
    · rw [if_neg hs,if_neg (by omega)]
  | inr j=>
    simp only [actualRecordState,Sum.elim_inr]
    rw [hh,hy]
    exact congrFun (boundary_state_time_shift (P j.1) B (fun u=>if start≤u then q u else 0)
      (preservedResponse start q (c j.1)) N t) j.2

end GramCov.RecordMeasure
