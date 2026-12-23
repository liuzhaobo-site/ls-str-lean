import Paper.BurstWeakEnergy
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Polynomial PowerSeries MeasureTheory Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure
open GramCov.SourceWeak Paper002.Moment.BurstWindow

-- latex/main.tex:1041-1048. Each original lag is counted with its real recorded negative-time prefix.
theorem weak_lag_prefix_energy (k T : ℕ) (f : ℤ → ℝ) :
    (∑t∈Finset.range T,‖WithLp.toLp 2 (fun i : Fin (k+1)=>f ((t:ℤ)-(i:ℤ)))‖^2)≤
      (k+1:ℕ)*((∑t∈Finset.range T,(f (t:ℤ))^2)+‖WithLp.toLp 2 (weakEndState f 0 k)‖^2) := by
  classical
  let g:=fun j : ℕ=>(f ((j:ℤ)-(k:ℤ)))^2
  have hfull : (∑j∈Finset.range (k+T),g j)=
      (∑t∈Finset.range T,(f (t:ℤ))^2)+‖WithLp.toLp 2 (weakEndState f 0 k)‖^2:=by
    rw [Finset.sum_range_add]
    have hp : (∑j∈Finset.range k,g j)=‖WithLp.toLp 2 (weakEndState f 0 k)‖^2:=by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [PiLp.toLp_apply,weakEndState,zero_sub,Real.norm_eq_abs,sq_abs]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>(f (-(i:ℤ)-1))^2) k]
      have he:=Finset.sum_range_reflect (fun i : ℕ=>(f (-(i:ℤ)-1))^2) k
      convert he using 1
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [g]
      have hjk:=Finset.mem_range.mp hj
      congr 2
      omega
    rw [hp]
    have hn : (∑j∈Finset.range T,g (k+j))=∑t∈Finset.range T,(f (t:ℤ))^2:=by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [g]
      congr 2
      push_cast
      ring
    rw [hn,add_comm]
  have hlag (i : Fin (k+1)) : (∑t∈Finset.range T,(f ((t:ℤ)-(i:ℤ)))^2)≤∑j∈Finset.range (k+T),g j:=by
    let z:=fun t : ℕ=>k+t-i.val
    have hinj : Set.InjOn z (Finset.range T):=by
      intro a ha b hb he
      dsimp only [z] at he
      have hi:=i.isLt
      omega
    have hz : Finset.image z (Finset.range T)⊆Finset.range (k+T):=by
      intro j hj
      obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hj
      have htT:=Finset.mem_range.mp ht
      simp only [Finset.mem_range]
      dsimp only [z]
      omega
    have he : (∑t∈Finset.range T,(f ((t:ℤ)-(i:ℤ)))^2)=
        ∑j∈Finset.image z (Finset.range T),g j:=by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro t ht
      dsimp only [g,z]
      have hi:=i.isLt
      congr 2
      omega
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg hz (fun j _ _=>sq_nonneg _)
  simp only [EuclideanSpace.norm_sq_eq,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
  rw [Finset.sum_comm]
  have hh:=Finset.sum_le_sum (s:=Finset.univ) (fun i hi=>hlag i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh.trans_eq (by rw [hfull];simp only [EuclideanSpace.norm_sq_eq,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs])

theorem initial_known_weak_negative_history (D : ℝ[X]) (c : ℕ → ℝ) (q r : ℤ → ℝ)
    (t : ℤ) (ht : t<0) : initialKnownWeakSignal D c q r t=q t := by
  simp only [initialKnownWeakSignal,if_neg (by omega : ¬0≤t)]

theorem residual_weak_negative_history (c : ℕ → ℝ) (ε : ℤ → ℝ)
    (t : ℤ) (ht : t<0) : residualWeakSignal c ε t=0 := by
  simp only [residualWeakSignal,futureFilterResponse,if_neg (by omega : ¬0≤t)]

end GramCov.RecordMeasure
