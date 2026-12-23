import Paper.RecordInverse
import Paper.RecordRecurrence

set_option autoImplicit false
namespace GramCov.RecordMeasure
open Matrix MeasureTheory
open scoped BigOperators

theorem finite_outer_sum_operator_bound {m d : ℕ} (I : Finset ℤ)
    (x : ℤ → Fin m → ℝ) (y : ℤ → Fin d → ℝ) (X Y : ℝ) (hX : 0≤X) (hY : 0≤Y)
    (hx : ∀ t∈I,∀ i,|x t i|≤X) (hy : ∀ t∈I,∀ j,|y t j|≤Y) :
    ‖euclideanOperator (∑ t∈I,Matrix.vecMulVec (x t) (y t))‖≤
      Real.sqrt ((m:ℝ)*(d:ℝ))*((I.card:ℝ)*X*Y) := by
  apply real_operator_norm_of_entries _ _ (by positivity)
  intro i j
  simp only [Matrix.sum_apply,Matrix.vecMulVec_apply]
  calc
    _ ≤ ∑ t∈I,|x t i*y t j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t∈I,X*Y := by
      apply Finset.sum_le_sum
      intro t ht
      rw [abs_mul]
      exact mul_le_mul (hx t ht i) (hy t ht j) (abs_nonneg _) hX
    _ = (I.card:ℝ)*X*Y :=by simp only [Finset.sum_const, nsmul_eq_mul];ring

theorem retained_record_uniform_bound (a b : ℤ) (q : ℤ → ℝ) (Y : ℝ) (hY : 0≤Y)
    (hq : ∀ t : ℤ,|q t|≤Y) : ∀ t : ℤ,|retainedRecord a b q t|≤Y := by
  intro t
  rw [retained_record_apply]
  split_ifs
  · exact hq t
  · simpa only [abs_zero] using hY

theorem causal_absolute_sum_le_tsum (h : ℤ →₀ ℝ) (c : ℕ → ℝ)
    (hc : Summable (fun n : ℕ=>|c n|)) (t : ℤ) :
    (∑ l∈h.support,|realCausalCoefficient c (t-l)|)≤∑' n : ℕ,|c n| := by
  classical
  let J : Finset ℤ:=h.support.filter (fun l=>0≤t-l)
  have hfilter : (∑ l∈h.support,|realCausalCoefficient c (t-l)|)=
      ∑ l∈J,|c (t-l).toNat| := by
    dsimp only [J]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hh : 0≤t-l
    · simp only [realCausalCoefficient,if_pos hh]
    · simp only [realCausalCoefficient,if_neg hh,abs_zero]
  rw [hfilter]
  have hinj : Set.InjOn (fun l : ℤ=>(t-l).toNat) J := by
    intro l hl r hr he
    have hln:=(Finset.mem_filter.mp hl).2
    have hrn:=(Finset.mem_filter.mp hr).2
    change (t-l).toNat=(t-r).toNat at he
    omega
  have himage : (∑ n∈J.image (fun l : ℤ=>(t-l).toNat),|c n|)=∑ l∈J,|c (t-l).toNat| :=
    Finset.sum_image hinj
  rw [←himage]
  exact hc.sum_le_tsum _ (fun n hn=>abs_nonneg _)

theorem actual_record_response_uniform_bound (h : ℤ →₀ ℝ) (c : ℕ → ℝ)
    (hc : Summable (fun n : ℕ=>|c n|)) (Y : ℝ) (hY : 0≤Y)
    (hh : ∀ t : ℤ,|h t|≤Y) (t : ℤ) :
    |realRecordResponse h c t|≤Y*(∑' n : ℕ,|c n|) := by
  change |∑ l∈h.support,h l*realCausalCoefficient c (t-l)|≤_
  calc
    _ ≤ ∑ l∈h.support,|h l*realCausalCoefficient c (t-l)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l∈h.support,Y*|realCausalCoefficient c (t-l)| := by
      apply Finset.sum_le_sum
      intro l hl
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hh l) (abs_nonneg _)
    _ = Y*(∑ l∈h.support,|realCausalCoefficient c (t-l)|) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (causal_absolute_sum_le_tsum h c hc t) hY

end GramCov.RecordMeasure
