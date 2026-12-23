import LegacyPaper002.IntervalMatrix
import LegacyPaper002.DyadicMoment
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace Paper002.Moment

noncomputable def cellLeft (D : ℝ) (k j : ℕ) : ℝ := D * (j : ℝ) / (2 : ℝ)^k
noncomputable def dyadicIndex (D x : ℝ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if cellLeft D (k+1) (2*dyadicIndex D x k+1) ≤ x
      then 2*dyadicIndex D x k+1 else 2*dyadicIndex D x k
noncomputable def dyadicApprox (D x : ℝ) (k : ℕ) : ℝ := cellLeft D k (dyadicIndex D x k)

theorem dyadic_index_bound (D x : ℝ) (k : ℕ) : dyadicIndex D x k < 2^k := by
  induction k with
  | zero => simp [dyadicIndex]
  | succ k ih =>
    rw [dyadicIndex]
    split_ifs <;> rw [pow_succ] <;> omega

theorem cell_left_double (D : ℝ) (k j : ℕ) : cellLeft D (k+1) (2*j) = cellLeft D k j := by
  unfold cellLeft
  simp only [Nat.cast_mul,Nat.cast_ofNat,pow_succ]
  field_simp
  <;> ring

theorem cell_right_double (D : ℝ) (k j : ℕ) :
    cellLeft D (k+1) (2*j+1) = cellLeft D k j + D/(2 : ℝ)^(k+1) := by
  unfold cellLeft
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_succ]
  field_simp
  <;> ring

theorem dyadic_approx_zero (D x : ℝ) : dyadicApprox D x 0 = 0 := by
  simp [dyadicApprox,dyadicIndex,cellLeft]

theorem dyadic_approx_step (D x : ℝ) (k : ℕ) :
    dyadicApprox D x (k+1) = if dyadicApprox D x k + D/(2 : ℝ)^(k+1) ≤ x
      then dyadicApprox D x k + D/(2 : ℝ)^(k+1) else dyadicApprox D x k := by
  simp only [dyadicApprox,dyadicIndex,cell_right_double]
  split_ifs <;> simp_all only [cell_left_double,cell_right_double]

theorem dyadic_approx_bounds (D x : ℝ) (hD : 0 ≤ D) (hx : 0 ≤ x) (hxD : x ≤ D) (k : ℕ) :
    0 ≤ dyadicApprox D x k ∧ dyadicApprox D x k ≤ x ∧ x-dyadicApprox D x k ≤ D/(2 : ℝ)^k := by
  induction k with
  | zero => simpa only [dyadic_approx_zero,pow_zero,div_one,sub_zero] using And.intro le_rfl (And.intro hx hxD)
  | succ k ih =>
    have hw : 0 ≤ D/(2 : ℝ)^(k+1) := div_nonneg hD (pow_nonneg (by norm_num) _)
    have he : D/(2 : ℝ)^k = 2*(D/(2 : ℝ)^(k+1)) := by
      rw [pow_succ]
      field_simp
      <;> ring
    rw [dyadic_approx_step]
    split_ifs with hadd
    · exact ⟨add_nonneg ih.1 hw,hadd,by linarith [ih.2.2]⟩
    · exact ⟨ih.1,ih.2.1,by linarith⟩

theorem dyadic_approx_increasing (D x : ℝ) (hD : 0 ≤ D) (k : ℕ) :
    dyadicApprox D x k ≤ dyadicApprox D x (k+1) := by
  rw [dyadic_approx_step]
  split_ifs
  · exact le_add_of_nonneg_right (div_nonneg hD (pow_nonneg (by norm_num) _))
  · exact le_rfl

theorem interval_mass_prefix_split (a z x : ℝ) (ha : 0 ≤ a) (haz : a ≤ z) :
    intervalMass 0 z x = intervalMass 0 a x + intervalMass a z x := by
  unfold intervalMass
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem interval_weight_prefix_split (a z : ℝ) (ha : 0 ≤ a) (haz : a ≤ z)
    (b : ℕ → ℝ) (j : ℕ) :
    intervalWeight 0 z b j = intervalWeight 0 a b j + intervalWeight a z b j := by
  unfold intervalWeight
  rw [interval_mass_prefix_split a z _ ha haz, interval_mass_prefix_split a z _ ha haz]
  ring

theorem interval_weight_empty (a : ℝ) (b : ℕ → ℝ) (j : ℕ) : intervalWeight a a b j = 0 := by
  have he (x : ℝ) : intervalMass a a x = 0 :=
    max_eq_left (sub_nonpos.mpr (min_le_right x a))
  simp only [intervalWeight,he,sub_self,zero_div]


theorem dyadic_approx_tendsto (D x : ℝ) (hD : 0 ≤ D) (hx : 0 ≤ x) (hxD : x ≤ D) :
    Tendsto (dyadicApprox D x) atTop (𝓝 x) := by
  have hw : Tendsto (fun k : ℕ => D/(2 : ℝ)^k) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1 : ℝ)/2 < 1)).const_mul D
    simpa only [mul_zero,div_pow,one_pow,div_eq_mul_inv,one_mul,inv_pow] using h
  have he : Tendsto (fun k => x-dyadicApprox D x k) atTop (𝓝 0) :=
    squeeze_zero (fun k => sub_nonneg.mpr (dyadic_approx_bounds D x hD hx hxD k).2.1)
      (fun k => (dyadic_approx_bounds D x hD hx hxD k).2.2) hw
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).sub he
  simpa only [sub_sub_cancel,sub_zero] using h

theorem interval_weight_continuous_right (a : ℝ) (b : ℕ → ℝ) (j : ℕ) :
    Continuous (fun z => intervalWeight a z b j) := by
  unfold intervalWeight intervalMass
  fun_prop

theorem dyadic_weight_telescope (D x : ℝ) (hD : 0 ≤ D) (hx : 0 ≤ x) (hxD : x ≤ D)
    (b : ℕ → ℝ) (j N : ℕ) :
    intervalWeight 0 (dyadicApprox D x N) b j =
      ∑ k ∈ Finset.range N, intervalWeight (dyadicApprox D x k) (dyadicApprox D x (k+1)) b j := by
  induction N with
  | zero => simp only [dyadic_approx_zero,interval_weight_empty,Finset.range_zero,Finset.sum_empty]
  | succ N ih =>
    rw [Finset.sum_range_succ,← ih]
    exact interval_weight_prefix_split _ _ (dyadic_approx_bounds D x hD hx hxD N).1
      (dyadic_approx_increasing D x hD N) b j

theorem dyadic_weight_limit (D x : ℝ) (hD : 0 ≤ D) (hx : 0 ≤ x) (hxD : x ≤ D)
    (b : ℕ → ℝ) (j : ℕ) :
    Tendsto (fun N => ∑ k ∈ Finset.range N,
      intervalWeight (dyadicApprox D x k) (dyadicApprox D x (k+1)) b j)
      atTop (𝓝 (intervalWeight 0 x b j)) := by
  simp only [← dyadic_weight_telescope D x hD hx hxD b j]
  exact (interval_weight_continuous_right 0 b j).continuousAt.tendsto.comp
    (dyadic_approx_tendsto D x hD hx hxD)

theorem energy_prefix_monotone (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) : Monotone (energyPrefix b) := by
  intro n m hnm
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) (fun j _ _ => hb j)

theorem energy_prefix_nonnegative (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (n : ℕ) :
    0 ≤ energyPrefix b n := Finset.sum_nonneg (fun j _ => hb j)

theorem interval_weight_after_level (a z : ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (t j : ℕ) (hz : z ≤ energyPrefix b t) (htj : t ≤ j) : intervalWeight a z b j = 0 := by
  have hj : z ≤ energyPrefix b j := hz.trans (energy_prefix_monotone b hb htj)
  have hj1 : z ≤ energyPrefix b (j+1) := hj.trans (energy_prefix_monotone b hb (Nat.le_succ j))
  simp only [intervalWeight,intervalMass,min_eq_right hj,min_eq_right hj1,sub_self,zero_div]

theorem interval_end_before_level (a z : ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (T t : ℕ) (hz : z ≤ energyPrefix b t) : intervalEnd a z b T ≤ t := by
  apply Finset.sup_le
  intro j hj
  by_cases hp : 0 < intervalWeight a z b j
  · simp only [if_pos hp]
    by_contra h
    have hzero := interval_weight_after_level a z b hb t j hz (by omega)
    rw [hzero] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  · simp only [if_neg hp]
    exact Nat.zero_le t

noncomputable def intervalSum (a z : ℝ) (b q : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ j ∈ Finset.range T, intervalWeight a z b j * q j

theorem interval_sum_continuous_right (a : ℝ) (b q : ℕ → ℝ) (T : ℕ) :
    Continuous (fun z => intervalSum a z b q T) := by
  apply continuous_finset_sum
  intro j hj
  exact (interval_weight_continuous_right a b j).mul continuous_const

theorem interval_sum_empty (a : ℝ) (b q : ℕ → ℝ) (T : ℕ) : intervalSum a a b q T = 0 := by
  simp [intervalSum,interval_weight_empty]

theorem dyadic_sum_telescope (D x : ℝ) (hD : 0 ≤ D) (hx : 0 ≤ x) (hxD : x ≤ D)
    (b q : ℕ → ℝ) (T N : ℕ) :
    intervalSum 0 (dyadicApprox D x N) b q T = ∑ k ∈ Finset.range N,
      intervalSum (dyadicApprox D x k) (dyadicApprox D x (k+1)) b q T := by
  unfold intervalSum
  simp_rw [dyadic_weight_telescope D x hD hx hxD b]
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

theorem dyadic_sum_limit (D x : ℝ) (hD : 0 ≤ D) (hx : 0 ≤ x) (hxD : x ≤ D)
    (b q : ℕ → ℝ) (T : ℕ) :
    Tendsto (fun N => ∑ k ∈ Finset.range N,
      intervalSum (dyadicApprox D x k) (dyadicApprox D x (k+1)) b q T)
      atTop (𝓝 (intervalSum 0 x b q T)) := by
  simp only [← dyadic_sum_telescope D x hD hx hxD b q T]
  exact (interval_sum_continuous_right 0 b q T).continuousAt.tendsto.comp
    (dyadic_approx_tendsto D x hD hx hxD)

theorem interval_sum_actual_prefix (b q : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hq : ∀ j, b j = 0 → q j = 0) (T t : ℕ) (ht : t ≤ T) :
    intervalSum 0 (energyPrefix b t) b q T = ∑ j ∈ Finset.range t, q j := by
  have hterm (j : ℕ) (hj : j < t) : intervalWeight 0 (energyPrefix b t) b j * q j = q j := by
    by_cases hbj : b j = 0
    · rw [hq j hbj,mul_zero]
    · have hpref : energyPrefix b (j+1) ≤ energyPrefix b t := energy_prefix_monotone b hb (by omega)
      have hpre : energyPrefix b j ≤ energyPrefix b t := energy_prefix_monotone b hb (by omega)
      have hnonneg := energy_prefix_nonnegative b hb j
      have hnonneg1 := energy_prefix_nonnegative b hb (j+1)
      unfold intervalWeight intervalMass
      rw [min_eq_left hpref,min_eq_left hpre]
      simp only [sub_zero,max_eq_right hnonneg,max_eq_right hnonneg1]
      rw [energy_prefix_successor,add_sub_cancel_left]
      rw [div_self hbj,one_mul]
  have hsum : (∑ j ∈ Finset.range T, intervalWeight 0 (energyPrefix b t) b j * q j) =
      ∑ j ∈ Finset.range t, intervalWeight 0 (energyPrefix b t) b j * q j := by
    symm
    apply Finset.sum_subset (Finset.range_mono ht)
    intro j hj hjt
    rw [interval_weight_after_level 0 (energyPrefix b t) b hb t j le_rfl (by simpa using hjt),zero_mul]
  exact hsum.trans (Finset.sum_congr rfl (fun j hj => hterm j (Finset.mem_range.mp hj)))

theorem dyadic_interval_step_bound (D x : ℝ) (b q : ℕ → ℝ) (T : ℕ)
    (V : ℕ → ℝ) (hV : ∀ k, 0 ≤ V k)
    (hcell : ∀ k j, j < 2^k → cellLeft D k (j+1) ≤ x →
      |intervalSum (cellLeft D k j) (cellLeft D k (j+1)) b q T| ≤ V k) (k : ℕ) :
    |intervalSum (dyadicApprox D x k) (dyadicApprox D x (k+1)) b q T| ≤ V (k+1) := by
  rw [dyadic_approx_step]
  split_ifs with h
  · have hj : 2*dyadicIndex D x k < 2^(k+1) := by
      have hi := dyadic_index_bound D x k
      rw [pow_succ]
      omega
    have he : cellLeft D (k+1) (2*dyadicIndex D x k+1) =
        dyadicApprox D x k + D/(2 : ℝ)^(k+1) := cell_right_double D k _
    have hl : cellLeft D (k+1) (2*dyadicIndex D x k) = dyadicApprox D x k := cell_left_double D k _
    simpa only [hl,he] using hcell (k+1) (2*dyadicIndex D x k) hj (he.trans_le h)
  · simpa only [interval_sum_empty,abs_zero] using hV (k+1)

theorem dyadic_prefix_pointwise_bound (D x : ℝ) (hD : 0 ≤ D) (hx : 0 ≤ x) (hxD : x ≤ D)
    (b q : ℕ → ℝ) (T : ℕ)
    (V : ℕ → ℝ) (hV : ∀ k, 0 ≤ V k)
    (hcell : ∀ k j, j < 2^k → cellLeft D k (j+1) ≤ x →
      |intervalSum (cellLeft D k j) (cellLeft D k (j+1)) b q T| ≤ V k)
    (p : ℝ) (hp : 0 ≤ p) :
    ENNReal.ofReal (|intervalSum 0 x b q T| ^ p) ≤
      ⨆ N : ℕ, ENNReal.ofReal ((∑ k ∈ Finset.range N, V k) ^ p) := by
  have hbound (N : ℕ) :
      |intervalSum 0 (dyadicApprox D x N) b q T| ≤ ∑ k ∈ Finset.range (N+1), V k := by
    rw [dyadic_sum_telescope D x hD hx hxD b q T N]
    calc
      _ ≤ ∑ k ∈ Finset.range N,
          |intervalSum (dyadicApprox D x k) (dyadicApprox D x (k+1)) b q T| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, V (k+1) := Finset.sum_le_sum (fun k _ =>
        dyadic_interval_step_bound D x b q T V hV hcell k)
      _ ≤ _ := by rw [Finset.sum_range_succ']; exact le_add_of_nonneg_right (hV 0)
  have ht := (interval_sum_continuous_right 0 b q T).continuousAt.tendsto.comp
    (dyadic_approx_tendsto D x hD hx hxD)
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.abs.rpow_const (.inr hp))
  apply le_of_tendsto hlim
  exact Filter.Eventually.of_forall (fun N =>
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hbound N) hp)).trans
      (le_iSup (fun N => ENNReal.ofReal ((∑ k ∈ Finset.range N, V k) ^ p)) (N+1)))

end Paper002.Moment
