import Paper.RecordError
import Paper.RecordStateEnergy

set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix
open scoped BigOperators

/-- The true source boundary matrices obey the claimed scale in a complete state containing the explicitly constructed preserved filter coordinates. -/
theorem actual_record_boundary_full_state_uniform {m : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X]) (k : ℕ)
    (c : Fin m → ℕ → ℝ) (hcabs : ∀ s,Summable (fun n : ℕ=>|c s n|))
    (originalPriorWeak : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (qinit : ℤ → ℝ) (Y : ℝ) (hY : 0≤Y) :
    ∃ C : ℝ,0≤C ∧ ∀ (N T : ℕ) (q qr : ℤ → ℝ),
      B.coeff 0≠0 → (∀ s,(B : PowerSeries ℝ)*PowerSeries.mk (c s)=(P s : PowerSeries ℝ)) →
      (∀ t : ℤ,t<0 → q t=qinit t) → (∀ t : ℤ,|qr t|≤Y) →
      ∀ {r : ℕ} (extra : Fin r → ℝ),
      let h:=retainedRecord (-(k:ℤ)) (N:ℤ) q
      let ref:=retainedRecord 0 (T:ℤ) qr
      let I:=Finset.Ico (-(k:ℤ)) (0:ℤ)
      let O:=Finset.Ico (N:ℤ) ((N:ℤ)+(k:ℤ))
      let R:=Finset.Ico (T:ℤ) ((T:ℤ)+(k:ℤ))
      ‖euclideanOperator (originalPriorWeak-recordWeakRows h k I-recordWeakRows h k O-recordWeakRows ref k R)‖+
      ‖euclideanOperator (-recordCrossRows h c k I-recordCrossRows h c k O-recordCrossRows ref c k R)‖≤
        C*(1+‖WithLp.toLp 2 (Sum.elim extra (actualRecordState P B k (-(k:ℤ)) (N:ℤ) q c))‖^2) := by
  obtain ⟨C,hC,hbound⟩:=actual_record_boundary_uniform P B k c hcabs originalPriorWeak qinit Y hY
  refine ⟨C,hC,?_⟩
  intro N T q qr hB hc hinit hqr r extra
  have hh:=hbound N T q qr hB hc hinit hqr
  dsimp only at hh ⊢
  exact hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (actual_record_state_energy_in_full_state P B k (-(k:ℤ)) (N:ℤ) q c extra) 1) hC)

theorem source_entry_ratio_absorbs_boundary {ι : Type*} [Fintype ι]
    (C V H L ζ : ℝ) (a : ι → ℝ) (hC : 0≤C) (hV : 0≤V) (hH : 0≤H) (hL : 0<L)
    (hratio : (V+‖WithLp.toLp 2 a‖^2+1+Real.log (1+H/L))/L≤ζ)
    (hζ : ζ≤1/(2*(C+1))) : C*(1+‖WithLp.toLp 2 a‖^2)≤L/2 := by
  have hden : 0<2*(C+1) :=by linarith
  have hlog : 0≤Real.log (1+H/L) :=Real.log_nonneg (by have :=div_nonneg hH hL.le;linarith)
  have hbudget : 1+‖WithLp.toLp 2 a‖^2≤V+‖WithLp.toLp 2 a‖^2+1+Real.log (1+H/L) :=by linarith
  have hprod:=(div_le_div_iff₀ hL hden).mp (hratio.trans hζ)
  have hmul:=mul_le_mul_of_nonneg_left hbudget hden.le
  have hh : 2*C*(1+‖WithLp.toLp 2 a‖^2)≤L := by
    have hbig : 2*C*(1+‖WithLp.toLp 2 a‖^2)≤2*(C+1)*(1+‖WithLp.toLp 2 a‖^2) :=by
      nlinarith [sq_nonneg ‖WithLp.toLp 2 a‖]
    exact hbig.trans (hmul.trans (by nlinarith [hprod]))
  linarith

end GramCov.RecordMeasure
