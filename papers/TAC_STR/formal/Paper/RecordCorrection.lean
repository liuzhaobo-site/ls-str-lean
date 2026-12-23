import Paper.RecordState
import Paper.RecordBounds

set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix
open scoped BigOperators

noncomputable def actualRecordEndEnergy {m : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X]) (k : ℕ)
    (a b : ℤ) (q : ℤ → ℝ) (c : Fin m → ℕ → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (weakEndState (fun t=>if a≤t then q t else 0) b k)‖^2+
    ∑ s : Fin m,‖WithLp.toLp 2 (boundaryState (P s) B (fun t=>if a≤t then q t else 0)
      (preservedResponse a q (c s)) b)‖^2

theorem retained_weak_state_is_preserved (a b : ℤ) (q : ℤ → ℝ) (k : ℕ) :
    weakEndState (retainedRecord a b q) b k=weakEndState (fun t=>if a≤t then q t else 0) b k := by
  funext i
  simp only [weakEndState,retained_record_apply]
  have ht : b-(i.val:ℤ)-1<b :=by omega
  simp only [and_iff_left ht]

theorem actual_record_end_energy_nonneg {m : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X]) (k : ℕ)
    (a b : ℤ) (q : ℤ → ℝ) (c : Fin m → ℕ → ℝ) :
    0≤actualRecordEndEnergy P B k a b q c := by
  unfold actualRecordEndEnergy
  positivity

theorem actual_record_end_weak_state_bound {m : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X]) (k : ℕ)
    (a b : ℤ) (q : ℤ → ℝ) (c : Fin m → ℕ → ℝ) :
    ‖WithLp.toLp 2 (weakEndState (fun t=>if a≤t then q t else 0) b k)‖≤
      Real.sqrt (actualRecordEndEnergy P B k a b q c) := by
  have he:=actual_record_end_energy_nonneg P B k a b q c
  have hs : ‖WithLp.toLp 2 (weakEndState (fun t=>if a≤t then q t else 0) b k)‖^2≤
      actualRecordEndEnergy P B k a b q c := by
    unfold actualRecordEndEnergy
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun s hs=>sq_nonneg _))
  nlinarith [Real.sq_sqrt he,Real.sqrt_nonneg (actualRecordEndEnergy P B k a b q c),
    norm_nonneg (WithLp.toLp 2 (weakEndState (fun t=>if a≤t then q t else 0) b k))]

theorem actual_record_end_filter_state_bound {m : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X]) (k : ℕ)
    (a b : ℤ) (q : ℤ → ℝ) (c : Fin m → ℕ → ℝ) (s : Fin m) :
    ‖WithLp.toLp 2 (boundaryState (P s) B (fun t=>if a≤t then q t else 0)
      (preservedResponse a q (c s)) b)‖≤Real.sqrt (actualRecordEndEnergy P B k a b q c) := by
  have he:=actual_record_end_energy_nonneg P B k a b q c
  have hs : ‖WithLp.toLp 2 (boundaryState (P s) B (fun t=>if a≤t then q t else 0)
      (preservedResponse a q (c s)) b)‖^2≤actualRecordEndEnergy P B k a b q c := by
    unfold actualRecordEndEnergy
    have hh:=Finset.single_le_sum (fun r hr=>sq_nonneg
      ‖WithLp.toLp 2 (boundaryState (P r) B (fun t=>if a≤t then q t else 0)
        (preservedResponse a q (c r)) b)‖) (Finset.mem_univ s)
    exact hh.trans (le_add_of_nonneg_left (sq_nonneg _))
  nlinarith [Real.sq_sqrt he,Real.sqrt_nonneg (actualRecordEndEnergy P B k a b q c),
    norm_nonneg (WithLp.toLp 2 (boundaryState (P s) B (fun t=>if a≤t then q t else 0)
      (preservedResponse a q (c s)) b))]

theorem actual_record_end_correction_bound {m : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X]) (k : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (a b : ℤ) (q : ℤ → ℝ) (c : Fin m → ℕ → ℝ),
      B.coeff 0≠0 → (∀ s,(B : PowerSeries ℝ)*PowerSeries.mk (c s)=(P s : PowerSeries ℝ)) →
      ‖euclideanOperator (∑ t∈Finset.Ico b (b+(k:ℤ)),
        Matrix.vecMulVec (fun i : Fin (k+1)=>retainedRecord a b q (t-(i:ℤ)))
          (fun i : Fin (k+1)=>retainedRecord a b q (t-(i:ℤ))))‖+
      ‖euclideanOperator (∑ t∈Finset.Ico b (b+(k:ℤ)),
        Matrix.vecMulVec (fun s=>realRecordResponse (retainedRecord a b q) (c s) t)
          (fun i : Fin (k+1)=>retainedRecord a b q (t-(i:ℤ))))‖≤
        C*actualRecordEndEnergy P B k a b q c := by
  classical
  choose Cs hCs hbound using (fun s : Fin m=>actual_record_end_preserved_output_uniform (P s) B k)
  let C0 : ℝ:=∑ s : Fin m,Cs s
  have hC0 : 0≤C0:=Finset.sum_nonneg (fun s hs=>hCs s)
  let C : ℝ:=Real.sqrt (((k+1:ℕ):ℝ)*((k+1:ℕ):ℝ))*(k:ℝ)+
    Real.sqrt ((m:ℝ)*((k+1:ℕ):ℝ))*(k:ℝ)*C0
  refine ⟨C,by positivity,?_⟩
  intro a b q c hB hc
  let E:=actualRecordEndEnergy P B k a b q c
  let M:=Real.sqrt E
  have hE : 0≤E:=actual_record_end_energy_nonneg P B k a b q c
  have hM : 0≤M:=Real.sqrt_nonneg E
  have hM2 : M^2=E:=Real.sq_sqrt hE
  have hweak (t : ℤ) (ht : t∈Finset.Ico b (b+(k:ℤ))) (i : Fin (k+1)) :
      |retainedRecord a b q (t-(i:ℤ))|≤M := by
    have ht':=Finset.mem_Ico.mp ht
    let n : ℕ:=(t-b).toNat
    have he : b+(n:ℤ)=t :=by dsimp only [n];omega
    have hn : n<k :=by dsimp only [n];omega
    have hh:=weak_end_lag_bound (retainedRecord a b q) b k (fun u hu=>by
      rw [retained_record_apply,if_neg];omega) n hn i
    rw [he,retained_weak_state_is_preserved] at hh
    exact hh.trans (actual_record_end_weak_state_bound P B k a b q c)
  have hstrong (t : ℤ) (ht : t∈Finset.Ico b (b+(k:ℤ))) (s : Fin m) :
      |realRecordResponse (retainedRecord a b q) (c s) t|≤C0*M := by
    have ht':=Finset.mem_Ico.mp ht
    let n : ℕ:=(t-b).toNat
    have he : b+(n:ℤ)=t :=by dsimp only [n];omega
    have hn : n<k :=by dsimp only [n];omega
    have hh:=hbound s a b q (c s) hB (hc s) n hn
    rw [he] at hh
    exact hh.trans (mul_le_mul (Finset.single_le_sum (fun r hr=>hCs r) (Finset.mem_univ s))
      (actual_record_end_filter_state_bound P B k a b q c s) (norm_nonneg _) hC0)
  have hcard : ((Finset.Ico b (b+(k:ℤ))).card:ℝ)=(k:ℝ) :=by simp
  have hw:=finite_outer_sum_operator_bound (Finset.Ico b (b+(k:ℤ)))
    (fun t i=>retainedRecord a b q (t-(i:ℤ))) (fun t i=>retainedRecord a b q (t-(i:ℤ)))
    M M hM hM hweak hweak
  have hs:=finite_outer_sum_operator_bound (Finset.Ico b (b+(k:ℤ)))
    (fun t s=>realRecordResponse (retainedRecord a b q) (c s) t) (fun t i=>retainedRecord a b q (t-(i:ℤ)))
    (C0*M) M (mul_nonneg hC0 hM) hM hstrong hweak
  rw [hcard] at hw hs
  have hh:=add_le_add hw hs
  convert hh using 1
  dsimp only [C]
  rw [show actualRecordEndEnergy P B k a b q c=M^2 from hM2.symm]
  ring

end GramCov.RecordMeasure
