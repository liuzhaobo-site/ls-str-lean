import Paper.RecordError

set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix
open scoped BigOperators

theorem integer_record_interval_sum_split {E : Type*} [AddCommMonoid E]
    (f : ℤ → E) (a b c : ℤ) (hab : a≤b) (hbc : b≤c) :
    (∑ t∈Finset.Ico a c,f t)=(∑ t∈Finset.Ico a b,f t)+(∑ t∈Finset.Ico b c,f t) := by
  rw [←Finset.Ico_union_Ico_eq_Ico hab hbc,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c)]

theorem real_record_gram_support_extension (h : ℤ →₀ ℝ) (d : ℕ) (I : Finset ℤ)
    (hI : recordTimes h d⊆I) :
    realRecordGram h d=∑ t∈I,Matrix.vecMulVec
      (fun i : Fin d=>h (t-(i:ℤ))) (fun i : Fin d=>h (t-(i:ℤ))) := by
  apply Finset.sum_subset hI
  intro t ht hnot
  ext i j
  simp only [Matrix.vecMulVec_apply,Matrix.zero_apply,record_lag_outside_times h d t hnot i,zero_mul]

theorem real_record_cross_support_extension {m : ℕ} (h : ℤ →₀ ℝ) (c : Fin m → ℕ → ℝ)
    (d : ℕ) (I : Finset ℤ) (hI : recordTimes h d⊆I) :
    realRecordCross h c d=∑ t∈I,Matrix.vecMulVec
      (fun s=>realRecordResponse h (c s) t) (fun i : Fin d=>h (t-(i:ℤ))) := by
  apply Finset.sum_subset hI
  intro t ht hnot
  ext i j
  simp only [Matrix.vecMulVec_apply,Matrix.zero_apply,record_lag_outside_times h d t hnot j,mul_zero]

theorem observed_record_gram_decomposition (k N : ℕ) (q : ℤ → ℝ) :
    realRecordGram (retainedRecord (-(k:ℤ)) (N:ℤ) q) (k+1)=
      recordWeakRows (retainedRecord (-(k:ℤ)) (N:ℤ) q) k (Finset.Ico (-(k:ℤ)) 0)+
      recordWeakRows (retainedRecord (-(k:ℤ)) (N:ℤ) q) k (Finset.Ico 0 (N:ℤ))+
      recordWeakRows (retainedRecord (-(k:ℤ)) (N:ℤ) q) k (Finset.Ico (N:ℤ) ((N:ℤ)+(k:ℤ))) := by
  rw [real_record_gram_support_extension _ _ _ (observed_record_boundary_support k N q)]
  rw [integer_record_interval_sum_split _ (-(k:ℤ)) 0 ((N:ℤ)+(k:ℤ)) (by omega) (by omega),
    integer_record_interval_sum_split _ 0 (N:ℤ) ((N:ℤ)+(k:ℤ)) (by omega) (by omega)]
  simp only [recordWeakRows,add_assoc]

theorem observed_record_cross_decomposition {m : ℕ} (k N : ℕ) (q : ℤ → ℝ) (c : Fin m → ℕ → ℝ) :
    realRecordCross (retainedRecord (-(k:ℤ)) (N:ℤ) q) c (k+1)=
      recordCrossRows (retainedRecord (-(k:ℤ)) (N:ℤ) q) c k (Finset.Ico (-(k:ℤ)) 0)+
      recordCrossRows (retainedRecord (-(k:ℤ)) (N:ℤ) q) c k (Finset.Ico 0 (N:ℤ))+
      recordCrossRows (retainedRecord (-(k:ℤ)) (N:ℤ) q) c k (Finset.Ico (N:ℤ) ((N:ℤ)+(k:ℤ))) := by
  rw [real_record_cross_support_extension _ _ _ _ (observed_record_boundary_support k N q)]
  rw [integer_record_interval_sum_split _ (-(k:ℤ)) 0 ((N:ℤ)+(k:ℤ)) (by omega) (by omega),
    integer_record_interval_sum_split _ 0 (N:ℤ) ((N:ℤ)+(k:ℤ)) (by omega) (by omega)]
  simp only [recordCrossRows,add_assoc]

theorem reference_record_gram_decomposition (k T : ℕ) (q : ℤ → ℝ) :
    realRecordGram (retainedRecord 0 (T:ℤ) q) (k+1)=
      recordWeakRows (retainedRecord 0 (T:ℤ) q) k (Finset.Ico 0 (T:ℤ))+
      recordWeakRows (retainedRecord 0 (T:ℤ) q) k (Finset.Ico (T:ℤ) ((T:ℤ)+(k:ℤ))) := by
  rw [real_record_gram_support_extension _ _ _ (reference_record_boundary_support k T q)]
  rw [integer_record_interval_sum_split _ 0 (T:ℤ) ((T:ℤ)+(k:ℤ)) (by omega) (by omega)]
  rfl

theorem reference_record_cross_decomposition {m : ℕ} (k T : ℕ) (q : ℤ → ℝ) (c : Fin m → ℕ → ℝ) :
    realRecordCross (retainedRecord 0 (T:ℤ) q) c (k+1)=
      recordCrossRows (retainedRecord 0 (T:ℤ) q) c k (Finset.Ico 0 (T:ℤ))+
      recordCrossRows (retainedRecord 0 (T:ℤ) q) c k (Finset.Ico (T:ℤ) ((T:ℤ)+(k:ℤ))) := by
  rw [real_record_cross_support_extension _ _ _ _ (reference_record_boundary_support k T q)]
  rw [integer_record_interval_sum_split _ 0 (T:ℤ) ((T:ℤ)+(k:ℤ)) (by omega) (by omega)]
  rfl

theorem observed_record_weak_interior (k N : ℕ) (q : ℤ → ℝ) :
    recordWeakRows (retainedRecord (-(k:ℤ)) (N:ℤ) q) k (Finset.Ico 0 (N:ℤ))=
      ∑ t∈Finset.Ico (0:ℤ) (N:ℤ),Matrix.vecMulVec
        (fun i : Fin (k+1)=>q (t-(i:ℤ))) (fun i : Fin (k+1)=>q (t-(i:ℤ))) := by
  ext i j
  simp only [recordWeakRows,Matrix.sum_apply,Matrix.vecMulVec_apply]
  apply Finset.sum_congr rfl
  intro t ht
  rw [observed_record_interior_lags k N q t ht i,observed_record_interior_lags k N q t ht j]

theorem observed_record_cross_interior {m : ℕ} (k N : ℕ) (q : ℤ → ℝ) (c : Fin m → ℕ → ℝ) :
    recordCrossRows (retainedRecord (-(k:ℤ)) (N:ℤ) q) c k (Finset.Ico 0 (N:ℤ))=
      ∑ t∈Finset.Ico (0:ℤ) (N:ℤ),Matrix.vecMulVec
        (fun s=>preservedResponse (-(k:ℤ)) q (c s) t) (fun i : Fin (k+1)=>q (t-(i:ℤ))) := by
  ext s j
  simp only [recordCrossRows,Matrix.sum_apply,Matrix.vecMulVec_apply]
  apply Finset.sum_congr rfl
  intro t ht
  rw [retained_response_before_end (-(k:ℤ)) (N:ℤ) q (c s) t (Finset.mem_Ico.mp ht).2,
    observed_record_interior_lags k N q t ht j]

theorem reference_record_weak_interior (k T : ℕ) (q : ℤ → ℝ) (hq : ∀ t : ℤ,t<0 → q t=0) :
    recordWeakRows (retainedRecord 0 (T:ℤ) q) k (Finset.Ico 0 (T:ℤ))=
      ∑ t∈Finset.Ico (0:ℤ) (T:ℤ),Matrix.vecMulVec
        (fun i : Fin (k+1)=>q (t-(i:ℤ))) (fun i : Fin (k+1)=>q (t-(i:ℤ))) := by
  ext i j
  simp only [recordWeakRows,Matrix.sum_apply,Matrix.vecMulVec_apply]
  apply Finset.sum_congr rfl
  intro t ht
  rw [reference_record_interior_lags k T q hq t ht i,reference_record_interior_lags k T q hq t ht j]

theorem reference_record_cross_interior {m : ℕ} (k T : ℕ) (q : ℤ → ℝ) (c : Fin m → ℕ → ℝ)
    (hq : ∀ t : ℤ,t<0 → q t=0) :
    recordCrossRows (retainedRecord 0 (T:ℤ) q) c k (Finset.Ico 0 (T:ℤ))=
      ∑ t∈Finset.Ico (0:ℤ) (T:ℤ),Matrix.vecMulVec
        (fun s=>preservedResponse 0 q (c s) t) (fun i : Fin (k+1)=>q (t-(i:ℤ))) := by
  ext s j
  simp only [recordCrossRows,Matrix.sum_apply,Matrix.vecMulVec_apply]
  apply Finset.sum_congr rfl
  intro t ht
  rw [retained_response_before_end 0 (T:ℤ) q (c s) t (Finset.mem_Ico.mp ht).2,
    reference_record_interior_lags k T q hq t ht j]

theorem source_record_weak_block_identity (k N T : ℕ) (q qr : ℤ → ℝ)
    (hqr : ∀ t : ℤ,t<0 → qr t=0) (originalPriorWeak : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (a : ℝ) :
    let h:=retainedRecord (-(k:ℤ)) (N:ℤ) q
    let ref:=retainedRecord 0 (T:ℤ) qr
    originalPriorWeak+
      (∑ t∈Finset.Ico (0:ℤ) (N:ℤ),Matrix.vecMulVec
        (fun i : Fin (k+1)=>q (t-(i:ℤ))) (fun i : Fin (k+1)=>q (t-(i:ℤ))))+
      (∑ t∈Finset.Ico (0:ℤ) (T:ℤ),Matrix.vecMulVec
        (fun i : Fin (k+1)=>qr (t-(i:ℤ))) (fun i : Fin (k+1)=>qr (t-(i:ℤ))))+
      a • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℝ)=
      realRecordGram h (k+1)+realRecordGram ref (k+1)+a • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℝ)+
        (originalPriorWeak-recordWeakRows h k (Finset.Ico (-(k:ℤ)) 0)-
          recordWeakRows h k (Finset.Ico (N:ℤ) ((N:ℤ)+(k:ℤ)))-
          recordWeakRows ref k (Finset.Ico (T:ℤ) ((T:ℤ)+(k:ℤ)))) := by
  dsimp only
  rw [←observed_record_weak_interior k N q,←reference_record_weak_interior k T qr hqr,
    observed_record_gram_decomposition,reference_record_gram_decomposition]
  abel

theorem source_record_cross_block_identity {m : ℕ} (k N T : ℕ) (q qr : ℤ → ℝ)
    (hqr : ∀ t : ℤ,t<0 → qr t=0) (c : Fin m → ℕ → ℝ)
    (x g : ℤ → Fin m → ℝ)
    (hx : ∀ t∈Finset.Ico (0:ℤ) (N:ℤ),∀ s,x t s=g t s+preservedResponse (-(k:ℤ)) q (c s) t)
    (originalPriorCross : Matrix (Fin m) (Fin (k+1)) ℝ) :
    let h:=retainedRecord (-(k:ℤ)) (N:ℤ) q
    let ref:=retainedRecord 0 (T:ℤ) qr
    originalPriorCross+
      (∑ t∈Finset.Ico (0:ℤ) (N:ℤ),Matrix.vecMulVec (x t) (fun i : Fin (k+1)=>q (t-(i:ℤ))))+
      (∑ t∈Finset.Ico (0:ℤ) (T:ℤ),Matrix.vecMulVec
        (fun s=>preservedResponse 0 qr (c s) t) (fun i : Fin (k+1)=>qr (t-(i:ℤ))))=
      realRecordCross h c (k+1)+realRecordCross ref c (k+1)+
        (originalPriorCross+∑ t∈Finset.Ico (0:ℤ) (N:ℤ),Matrix.vecMulVec (g t) (fun i : Fin (k+1)=>q (t-(i:ℤ))))+
        (-recordCrossRows h c k (Finset.Ico (-(k:ℤ)) 0)-
          recordCrossRows h c k (Finset.Ico (N:ℤ) ((N:ℤ)+(k:ℤ)))-
          recordCrossRows ref c k (Finset.Ico (T:ℤ) ((T:ℤ)+(k:ℤ)))) := by
  dsimp only
  have hxsum : (∑ t∈Finset.Ico (0:ℤ) (N:ℤ),Matrix.vecMulVec (x t) (fun i : Fin (k+1)=>q (t-(i:ℤ))))=
      (∑ t∈Finset.Ico (0:ℤ) (N:ℤ),Matrix.vecMulVec (g t) (fun i : Fin (k+1)=>q (t-(i:ℤ))))+
      recordCrossRows (retainedRecord (-(k:ℤ)) (N:ℤ) q) c k (Finset.Ico 0 (N:ℤ)) := by
    rw [observed_record_cross_interior]
    ext s j
    simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.vecMulVec_apply]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    rw [hx t ht s]
    ring
  rw [hxsum,←reference_record_cross_interior k T qr c hqr,
    observed_record_cross_decomposition,reference_record_cross_decomposition]
  abel

end GramCov.RecordMeasure
