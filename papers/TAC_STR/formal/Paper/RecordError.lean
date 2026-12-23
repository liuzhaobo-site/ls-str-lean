import Paper.RecordCorrection

set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix
open scoped BigOperators

noncomputable def recordWeakRows (h : ℤ →₀ ℝ) (k : ℕ) (I : Finset ℤ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  ∑ t∈I,Matrix.vecMulVec (fun i : Fin (k+1)=>h (t-(i:ℤ))) (fun i : Fin (k+1)=>h (t-(i:ℤ)))
noncomputable def recordCrossRows {m : ℕ} (h : ℤ →₀ ℝ) (c : Fin m → ℕ → ℝ) (k : ℕ)
    (I : Finset ℤ) : Matrix (Fin m) (Fin (k+1)) ℝ :=
  ∑ t∈I,Matrix.vecMulVec (fun s=>realRecordResponse h (c s) t) (fun i : Fin (k+1)=>h (t-(i:ℤ)))

theorem reference_end_correction_bound {m : ℕ} (c : Fin m → ℕ → ℝ)
    (hc : ∀ s,Summable (fun n : ℕ=>|c s n|)) (k : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (b : ℤ) (q : ℤ → ℝ) (Y : ℝ),0≤Y → (∀ t : ℤ,|q t|≤Y) →
      ‖euclideanOperator (recordWeakRows (retainedRecord 0 b q) k (Finset.Ico b (b+(k:ℤ))))‖+
      ‖euclideanOperator (recordCrossRows (retainedRecord 0 b q) c k (Finset.Ico b (b+(k:ℤ))))‖≤C*Y^2 := by
  let A : ℝ:=∑ s : Fin m,∑' n : ℕ,|c s n|
  have hA : 0≤A:=Finset.sum_nonneg (fun s hs=>tsum_nonneg (fun n=>abs_nonneg _))
  let C : ℝ:=Real.sqrt (((k+1:ℕ):ℝ)*((k+1:ℕ):ℝ))*(k:ℝ)+
    Real.sqrt ((m:ℝ)*((k+1:ℕ):ℝ))*(k:ℝ)*A
  refine ⟨C,by positivity,?_⟩
  intro b q Y hY hq
  have hweak (t : ℤ) (_ht : t∈Finset.Ico b (b+(k:ℤ))) (i : Fin (k+1)) :
      |retainedRecord 0 b q (t-(i:ℤ))|≤Y :=retained_record_uniform_bound 0 b q Y hY hq _
  have hstrong (t : ℤ) (_ht : t∈Finset.Ico b (b+(k:ℤ))) (s : Fin m) :
      |realRecordResponse (retainedRecord 0 b q) (c s) t|≤A*Y := by
    have hh:=actual_record_response_uniform_bound (retainedRecord 0 b q) (c s) (hc s) Y hY
      (retained_record_uniform_bound 0 b q Y hY hq) t
    have hAs : (∑' n : ℕ,|c s n|)≤A := by
      dsimp only [A]
      exact Finset.single_le_sum (fun (r : Fin m) hr=>tsum_nonneg (fun n : ℕ=>abs_nonneg (c r n))) (Finset.mem_univ s)
    exact hh.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hAs hY)
  have hw:=finite_outer_sum_operator_bound (Finset.Ico b (b+(k:ℤ)))
    (fun t i=>retainedRecord 0 b q (t-(i:ℤ))) (fun t i=>retainedRecord 0 b q (t-(i:ℤ)))
    Y Y hY hY hweak hweak
  have hs:=finite_outer_sum_operator_bound (Finset.Ico b (b+(k:ℤ)))
    (fun t s=>realRecordResponse (retainedRecord 0 b q) (c s) t) (fun t i=>retainedRecord 0 b q (t-(i:ℤ)))
    (A*Y) Y (mul_nonneg hA hY) hY hstrong hweak
  have hcard : ((Finset.Ico b (b+(k:ℤ))).card:ℝ)=(k:ℝ) :=by simp
  rw [hcard] at hw hs
  have hh:=add_le_add hw hs
  convert hh using 1
  dsimp only [C]
  ring

theorem fixed_negative_record (a : ℤ) (q qinit : ℤ → ℝ)
    (hq : ∀ t : ℤ,t<0 → q t=qinit t) : retainedRecord a 0 q=retainedRecord a 0 qinit := by
  ext t
  rw [retained_record_apply,retained_record_apply]
  split_ifs with ht
  · rw [hq t ht.2]
  · rfl

theorem initial_record_corrections_fixed {m : ℕ} (k N : ℕ) (q qinit : ℤ → ℝ)
    (c : Fin m → ℕ → ℝ) (hq : ∀ t : ℤ,t<0 → q t=qinit t) :
    recordWeakRows (retainedRecord (-(k:ℤ)) (N:ℤ) q) k (Finset.Ico (-(k:ℤ)) 0)=
      recordWeakRows (retainedRecord (-(k:ℤ)) 0 qinit) k (Finset.Ico (-(k:ℤ)) 0) ∧
    recordCrossRows (retainedRecord (-(k:ℤ)) (N:ℤ) q) c k (Finset.Ico (-(k:ℤ)) 0)=
      recordCrossRows (retainedRecord (-(k:ℤ)) 0 qinit) c k (Finset.Ico (-(k:ℤ)) 0) := by
  have hinit:=fixed_negative_record (-(k:ℤ)) q qinit hq
  constructor
  · ext i j
    simp only [recordWeakRows,Matrix.sum_apply,Matrix.vecMulVec_apply]
    apply Finset.sum_congr rfl
    intro t ht
    have ht0:=(Finset.mem_Ico.mp ht).2
    rw [retained_record_before_zero (-(k:ℤ)) N q _ (by omega),
      retained_record_before_zero (-(k:ℤ)) N q _ (by omega),hinit]
  · ext s j
    simp only [recordCrossRows,Matrix.sum_apply,Matrix.vecMulVec_apply]
    apply Finset.sum_congr rfl
    intro t ht
    have ht0:=(Finset.mem_Ico.mp ht).2
    rw [retained_response_before_zero (-(k:ℤ)) N q (c s) t ht0,
      retained_record_before_zero (-(k:ℤ)) N q _ (by omega),hinit]

theorem euclidean_operator_neg_record {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    euclideanOperator (-A)=-(euclideanOperator A) := by
  ext x i
  change ((-A)*ᵥWithLp.ofLp x) i=-(A*ᵥWithLp.ofLp x) i
  rw [Matrix.neg_mulVec]
  rfl

theorem record_error_norm_triangle {m d : ℕ} (P Iw Ow Rw : Matrix (Fin d) (Fin d) ℝ)
    (Ic Oc Rc : Matrix (Fin m) (Fin d) ℝ) :
    ‖euclideanOperator (P-Iw-Ow-Rw)‖+‖euclideanOperator (-Ic-Oc-Rc)‖≤
      ‖euclideanOperator P‖+(‖euclideanOperator Iw‖+‖euclideanOperator Ic‖)+
      (‖euclideanOperator Ow‖+‖euclideanOperator Oc‖)+
      (‖euclideanOperator Rw‖+‖euclideanOperator Rc‖) := by
  simp only [euclidean_operator_sub,euclidean_operator_neg_record]
  have h1:=norm_sub_le (euclideanOperator P) (euclideanOperator Iw)
  have h2:=norm_sub_le (euclideanOperator P-euclideanOperator Iw) (euclideanOperator Ow)
  have h3:=norm_sub_le (euclideanOperator P-euclideanOperator Iw-euclideanOperator Ow) (euclideanOperator Rw)
  have h4:=norm_sub_le (-(euclideanOperator Ic)) (euclideanOperator Oc)
  have h5:=norm_sub_le (-(euclideanOperator Ic)-euclideanOperator Oc) (euclideanOperator Rc)
  simp only [norm_neg] at h4
  linarith

/-- The source finite boundary corrections are bounded uniformly in N and the reference horizon by the actual preserved fixed-filter state energy. -/
theorem actual_record_boundary_uniform {m : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X]) (k : ℕ)
    (c : Fin m → ℕ → ℝ) (hcabs : ∀ s,Summable (fun n : ℕ=>|c s n|))
    (originalPriorWeak : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (qinit : ℤ → ℝ) (Y : ℝ) (hY : 0≤Y) :
    ∃ C : ℝ,0≤C ∧ ∀ (N T : ℕ) (q qr : ℤ → ℝ),
      B.coeff 0≠0 → (∀ s,(B : PowerSeries ℝ)*PowerSeries.mk (c s)=(P s : PowerSeries ℝ)) →
      (∀ t : ℤ,t<0 → q t=qinit t) → (∀ t : ℤ,|qr t|≤Y) →
      let h:=retainedRecord (-(k:ℤ)) (N:ℤ) q
      let r:=retainedRecord 0 (T:ℤ) qr
      let I:=Finset.Ico (-(k:ℤ)) (0:ℤ)
      let O:=Finset.Ico (N:ℤ) ((N:ℤ)+(k:ℤ))
      let R:=Finset.Ico (T:ℤ) ((T:ℤ)+(k:ℤ))
      ‖euclideanOperator (originalPriorWeak-recordWeakRows h k I-recordWeakRows h k O-recordWeakRows r k R)‖+
      ‖euclideanOperator (-recordCrossRows h c k I-recordCrossRows h c k O-recordCrossRows r c k R)‖≤
        C*(1+actualRecordEndEnergy P B k (-(k:ℤ)) (N:ℤ) q c) := by
  obtain ⟨Co,hCo,hobs⟩:=actual_record_end_correction_bound P B k
  obtain ⟨Cr,hCr,href⟩:=reference_end_correction_bound c hcabs k
  let hi:=retainedRecord (-(k:ℤ)) 0 qinit
  let I:=Finset.Ico (-(k:ℤ)) (0:ℤ)
  let A : ℝ:=‖euclideanOperator originalPriorWeak‖+
    (‖euclideanOperator (recordWeakRows hi k I)‖+‖euclideanOperator (recordCrossRows hi c k I)‖)+Cr*Y^2
  let C : ℝ:=A+Co
  have hA : 0≤A:=by dsimp only [A];positivity
  refine ⟨C,add_nonneg hA hCo,?_⟩
  intro N T q qr hB hc hinit hqr
  dsimp only
  have hfixed:=initial_record_corrections_fixed k N q qinit c hinit
  have ho:=hobs (-(k:ℤ)) (N:ℤ) q c hB hc
  have hr:=href (T:ℤ) qr Y hY hqr
  have htri:=record_error_norm_triangle originalPriorWeak
    (recordWeakRows (retainedRecord (-(k:ℤ)) (N:ℤ) q) k (Finset.Ico (-(k:ℤ)) 0))
    (recordWeakRows (retainedRecord (-(k:ℤ)) (N:ℤ) q) k (Finset.Ico (N:ℤ) ((N:ℤ)+(k:ℤ))))
    (recordWeakRows (retainedRecord 0 (T:ℤ) qr) k (Finset.Ico (T:ℤ) ((T:ℤ)+(k:ℤ))))
    (recordCrossRows (retainedRecord (-(k:ℤ)) (N:ℤ) q) c k (Finset.Ico (-(k:ℤ)) 0))
    (recordCrossRows (retainedRecord (-(k:ℤ)) (N:ℤ) q) c k (Finset.Ico (N:ℤ) ((N:ℤ)+(k:ℤ))))
    (recordCrossRows (retainedRecord 0 (T:ℤ) qr) c k (Finset.Ico (T:ℤ) ((T:ℤ)+(k:ℤ))))
  rw [hfixed.1,hfixed.2] at htri
  have hE:=actual_record_end_energy_nonneg P B k (-(k:ℤ)) (N:ℤ) q c
  rw [hfixed.1,hfixed.2]
  apply htri.trans
  change ‖euclideanOperator (recordWeakRows (retainedRecord (-(k:ℤ)) (N:ℤ) q) k
    (Finset.Ico (N:ℤ) ((N:ℤ)+(k:ℤ))))‖+
    ‖euclideanOperator (recordCrossRows (retainedRecord (-(k:ℤ)) (N:ℤ) q) c k
      (Finset.Ico (N:ℤ) ((N:ℤ)+(k:ℤ))))‖≤_ at ho
  have hAE:=mul_nonneg hA hE
  dsimp only [C,A,hi,I] at hAE ⊢
  nlinarith

end GramCov.RecordMeasure
