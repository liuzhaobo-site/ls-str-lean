import Paper.RecordStateEnergy
import Paper.RecordReference
import Paper.SourceRecordBound
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace GramCov.RecordMeasure

-- Source: latex/main.tex:228-235,325-329,977-979: retain the original filter history.
theorem retained_record_prefix_uniform (a b : ℤ) (q : ℤ → ℝ) (Y : ℝ) (hY : 0≤Y)
    (hq : ∀ t : ℤ,a≤t → t<b → |q t|≤Y) :
    ∀ t : ℤ,|retainedRecord a b q t|≤Y := by
  intro t
  rw [retained_record_apply]
  split_ifs with ht
  · exact hq t ht.1 ht.2
  · simpa only [abs_zero] using hY

theorem preserved_response_prefix_bound (a b : ℤ) (q : ℤ → ℝ) (c : ℕ → ℝ)
    (hc : Summable (fun n : ℕ => |c n|)) (Y : ℝ) (hY : 0≤Y)
    (hq : ∀ t : ℤ,a≤t → t<b → |q t|≤Y) (t : ℤ) (ht : t<b) :
    |preservedResponse a q c t|≤Y*(∑' n : ℕ,|c n|) := by
  have hh := actual_record_response_uniform_bound (retainedRecord a b q) c hc Y hY
    (retained_record_prefix_uniform a b q Y hY hq) t
  rw [retained_response_before_end a b q c t ht] at hh
  exact hh

theorem actual_record_state_prefix_bound {m : ℕ} (P : Fin m → ℝ[X]) (B : ℝ[X]) (k : ℕ)
    (c : Fin m → ℕ → ℝ) (hc : ∀ i,Summable (fun n : ℕ => |c i n|)) :
    ∃ C : ℝ,0<C ∧ ∀ (a b : ℤ) (q : ℤ → ℝ) (Y : ℝ),0≤Y →
      (∀ t : ℤ,a≤t → t<b → |q t|≤Y) →
      ‖WithLp.toLp 2 (actualRecordState P B k a b q c)‖^2≤C*Y^2 := by
  classical
  let K := 1+∑ i : Fin m,∑' n : ℕ,|c i n|
  have hK : 1≤K := by
    have hsum : 0≤∑ i : Fin m,∑' n : ℕ,|c i n| := Finset.sum_nonneg (fun _ _ => tsum_nonneg (fun _ => abs_nonneg _))
    dsimp [K]
    linarith
  let C := 1+(Fintype.card (ActualRecordStateIndex P B k):ℝ)*K^2
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro a b q Y hY hq
  have hinput (t : ℤ) (ht : t<b) : |(if a≤t then q t else 0)|≤Y := by
    split_ifs with ha
    · exact hq t ha ht
    · simpa only [abs_zero] using hY
  have hcoef (i : Fin m) : (∑' n : ℕ,|c i n|)≤K := by
    have hh : (∑' n : ℕ,|c i n|)≤∑ j : Fin m,∑' n : ℕ,|c j n| := by
      apply Finset.single_le_sum _ (Finset.mem_univ i)
      intro j hj
      exact tsum_nonneg (fun n => abs_nonneg (c j n))
    dsimp [K]
    linarith
  have hcoord (j : ActualRecordStateIndex P B k) : |actualRecordState P B k a b q c j|≤Y*K := by
    cases j with
    | inl j=>
      change |(if a≤b-(j.val:ℤ)-1 then q (b-(j.val:ℤ)-1) else 0)|≤Y*K
      exact (hinput _ (by omega)).trans (by nlinarith only [mul_nonneg hY (sub_nonneg.mpr hK)])
    | inr j=>
      rcases j with ⟨i,j⟩
      cases j with
      | inl j=>
        change |(if a≤b-(j.val:ℤ)-1 then q (b-(j.val:ℤ)-1) else 0)|≤Y*K
        exact (hinput _ (by omega)).trans (by nlinarith only [mul_nonneg hY (sub_nonneg.mpr hK)])
      | inr j=>
        change |preservedResponse a q (c i) (b-(j.val:ℤ)-1)|≤Y*K
        exact (preserved_response_prefix_bound a b q (c i) (hc i) Y hY hq _ (by omega)).trans
          (mul_le_mul_of_nonneg_left (hcoef i) hY)
  have hnorm : ‖WithLp.toLp 2 (actualRecordState P B k a b q c)‖^2≤
      (Fintype.card (ActualRecordStateIndex P B k):ℝ)*(Y*K)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _≤∑ _j : ActualRecordStateIndex P B k,(Y*K)^2 := by
        apply Finset.sum_le_sum
        intro j hj
        have hh := pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
        simpa only [Real.norm_eq_abs,sq_abs] using hh
      _=_ := by simp
  have hrest := mul_nonneg (by norm_num : (0:ℝ)≤1) (sq_nonneg Y)
  dsimp only [C]
  nlinarith only [hnorm,hrest]

end GramCov.RecordMeasure
