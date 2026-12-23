import LegacyPaper002.MatrixBounds

set_option autoImplicit false
open Real Matrix Finset MeasureTheory
namespace Paper002.Moment

noncomputable def intervalMass (a z x : ℝ) : ℝ := max 0 (min x z - a)
noncomputable def energyPrefix (b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, b j
noncomputable def intervalWeight (a z : ℝ) (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  (intervalMass a z (energyPrefix b (j + 1)) - intervalMass a z (energyPrefix b j)) / b j

theorem interval_mass_increment (a z x y : ℝ) (hxy : x ≤ y) :
    0 ≤ intervalMass a z y - intervalMass a z x ∧
      intervalMass a z y - intervalMass a z x ≤ y - x := by
  unfold intervalMass
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith

theorem interval_mass_bound (a z x : ℝ) (haz : a ≤ z) : intervalMass a z x ≤ z - a := by
  exact max_le (sub_nonneg.mpr haz) (sub_le_sub_right (min_le_right x z) a)

theorem interval_mass_overlap (a z x y : ℝ) (haz : a ≤ z) (hxy : x ≤ y) :
    intervalMass a z y - intervalMass a z x = max 0 (min y z - max a x) := by
  unfold intervalMass
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem energy_prefix_successor (b : ℕ → ℝ) (n : ℕ) :
    energyPrefix b (n + 1) = energyPrefix b n + b n := by
  exact Finset.sum_range_succ b n

theorem interval_weight_zero (a z : ℝ) (b : ℕ → ℝ) (j : ℕ) (hj : b j = 0) :
    intervalWeight a z b j = 0 := by simp only [intervalWeight, hj, div_zero]

theorem interval_weight_bounds (a z : ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (j : ℕ) :
    0 ≤ intervalWeight a z b j ∧ intervalWeight a z b j ≤ 1 := by
  have h := interval_mass_increment a z (energyPrefix b j) (energyPrefix b (j + 1))
    (by rw [energy_prefix_successor]; exact le_add_of_nonneg_right (hb j))
  rw [energy_prefix_successor] at h
  by_cases hj : b j = 0
  · rw [interval_weight_zero a z b j hj]
    norm_num
  · have hjp : 0 < b j := lt_of_le_of_ne (hb j) (Ne.symm hj)
    dsimp only [intervalWeight]
    rw [energy_prefix_successor]
    exact ⟨div_nonneg h.1 (hb j), (div_le_one hjp).mpr (by linarith [h.2])⟩

theorem interval_weight_mass (a z : ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (j : ℕ) :
    intervalWeight a z b j * b j =
      intervalMass a z (energyPrefix b (j + 1)) - intervalMass a z (energyPrefix b j) := by
  by_cases hj : b j = 0
  · simp only [intervalWeight, energy_prefix_successor, hj, add_zero, sub_self, zero_div, mul_zero]
  · exact div_mul_cancel₀ _ hj

theorem interval_weight_total_mass (a z : ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (N : ℕ) :
    (∑ j ∈ Finset.range N, intervalWeight a z b j * b j) =
      intervalMass a z (energyPrefix b N) - intervalMass a z 0 := by
  induction N with
  | zero => simp [energyPrefix]
  | succ N ih => rw [Finset.sum_range_succ, ih, interval_weight_mass a z b hb N]; ring

theorem interval_mass_at_zero (a z : ℝ) (ha : 0 ≤ a) : intervalMass a z 0 = 0 := by
  apply max_eq_left
  exact (sub_le_sub_right (min_le_left 0 z) a).trans (by linarith)

theorem interval_weight_total_bound (a z : ℝ) (ha : 0 ≤ a) (haz : a ≤ z)
    (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (N : ℕ) :
    (∑ j ∈ Finset.range N, intervalWeight a z b j * b j) ≤ z - a := by
  rw [interval_weight_total_mass a z b hb N, interval_mass_at_zero a z ha, sub_zero]
  exact interval_mass_bound a z _ haz

theorem interval_weight_total_exact (a z : ℝ) (ha : 0 ≤ a) (haz : a ≤ z)
    (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (N : ℕ) (hz : z ≤ energyPrefix b N) :
    (∑ j ∈ Finset.range N, intervalWeight a z b j * b j) = z - a := by
  rw [interval_weight_total_mass a z b hb N, interval_mass_at_zero a z ha, sub_zero]
  dsimp only [intervalMass]
  rw [min_eq_right hz, max_eq_right (sub_nonneg.mpr haz)]

theorem nonnegative_matrix_smul {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (hA : A.PosSemidef) (c : ℝ) (hc : 0 ≤ c) : (c • A).PosSemidef := by
  constructor
  · change (c • A)ᴴ = c • A
    rw [conjTranspose_smul, hA.1.eq, star_trivial]
  · intro x
    simp only [star_trivial, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (by simpa only [star_trivial] using hA.2 x)

theorem weighted_matrix_positive {ι n : Type*} [Fintype n] (I : Finset ι)
    (c : ι → ℝ) (A : ι → Matrix n n ℝ) (hc : ∀ i ∈ I, 0 ≤ c i)
    (hA : ∀ i ∈ I, (A i).PosSemidef) : (∑ i ∈ I, c i • A i).PosSemidef := by
  classical
  revert hc hA
  induction I using Finset.induction_on with
  | empty => intro _ _; simpa only [Finset.sum_empty] using (Matrix.PosSemidef.zero : (0 : Matrix n n ℝ).PosSemidef)
  | @insert i I hi ih =>
    intro hc hA
    rw [Finset.sum_insert hi]
    exact (nonnegative_matrix_smul (A i) (hA i (Finset.mem_insert_self i I)) (c i)
      (hc i (Finset.mem_insert_self i I))).add
      (ih (fun j hj => hc j (Finset.mem_insert_of_mem hj)) (fun j hj => hA j (Finset.mem_insert_of_mem hj)))

theorem weighted_bordered_sum {ι : Type*} {d : ℕ} (I : Finset ι) (c : ι → ℝ)
    (A : ι → Mat d) (C : ι → Vec d) (δ : ι → ℝ) :
    bordered (∑ i ∈ I, c i • A i) (∑ i ∈ I, c i • C i) (∑ i ∈ I, c i * δ i) =
      ∑ i ∈ I, c i • bordered (A i) (C i) (δ i) := by
  ext i j
  cases i <;> cases j <;> simp [bordered, Matrix.sum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem bordered_principal_positive {d : ℕ} (A : Mat d) (C : Vec d) (δ : ℝ)
    (hA : (bordered A C δ).PosSemidef) : A.PosSemidef := by
  simpa [bordered, Matrix.submatrix] using hA.submatrix Sum.inl

theorem weighted_quadratic {ι : Type*} {d : ℕ} (I : Finset ι) (c : ι → ℝ)
    (A : ι → Mat d) (x : Vec d) :
    x ⬝ᵥ ((∑ i ∈ I, c i • A i) *ᵥ x) = ∑ i ∈ I, c i * (x ⬝ᵥ (A i *ᵥ x)) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem weighted_prefix_domination {d : ℕ} (c : ℕ → ℝ) (A : ℕ → Mat d)
    (hc : ∀ j, 0 ≤ c j ∧ c j ≤ 1) (hA : ∀ j, (A j).PosSemidef)
    (r T : ℕ) (hrT : r ≤ T) (hsupport : ∀ j, j < T → r ≤ j → c j = 0) (x : Vec d) :
    x ⬝ᵥ ((∑ j ∈ Finset.range T, c j • A j) *ᵥ x) ≤
      ∑ j ∈ Finset.range r, x ⬝ᵥ (A j *ᵥ x) := by
  rw [weighted_quadratic]
  have he : (∑ j ∈ Finset.range r, c j * (x ⬝ᵥ (A j *ᵥ x))) =
      ∑ j ∈ Finset.range T, c j * (x ⬝ᵥ (A j *ᵥ x)) := by
    apply Finset.sum_subset (Finset.range_mono hrT)
    intro j hj hjr
    rw [hsupport j (Finset.mem_range.mp hj) (Nat.le_of_not_gt (fun h => hjr (Finset.mem_range.mpr h))), zero_mul]
  rw [← he]
  apply Finset.sum_le_sum
  intro j _
  have hp : 0 ≤ x ⬝ᵥ (A j *ᵥ x) := by simpa only [star_trivial] using (hA j).2 x
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc j).2 hp

noncomputable def intervalEnd (a z : ℝ) (b : ℕ → ℝ) (T : ℕ) : ℕ :=
  (Finset.range T).sup (fun j => if 0 < intervalWeight a z b j then j + 1 else 0)

theorem interval_end_le (a z : ℝ) (b : ℕ → ℝ) (T : ℕ) : intervalEnd a z b T ≤ T := by
  apply Finset.sup_le
  intro j hj
  split_ifs
  · exact Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  · exact Nat.zero_le T

theorem interval_weight_after_end (a z : ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (T j : ℕ) (hj : j < T) (hend : intervalEnd a z b T ≤ j) : intervalWeight a z b j = 0 := by
  have hc := interval_weight_bounds a z b hb j
  apply le_antisymm _ hc.1
  by_contra hn
  have hp : 0 < intervalWeight a z b j := lt_of_not_ge hn
  have h : j + 1 ≤ intervalEnd a z b T := by
    have h := Finset.le_sup (f := fun j => if 0 < intervalWeight a z b j then j + 1 else 0) (Finset.mem_range.mpr hj)
    simpa only [if_pos hp] using h
  omega

theorem interval_cross_energy {d : ℕ} (a z : ℝ) (ha : 0 ≤ a) (haz : a ≤ z)
    (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (A₀ : Mat d) (h₀ : A₀.PosDef)
    (A : ℕ → Mat d) (C : ℕ → Vec d) (δ : ℕ → ℝ)
    (hblock : ∀ j, (bordered (A j) (C j) (δ j)).PosSemidef)
    (K : ℝ) (hK : 0 ≤ K) (hδ : ∀ j, δ j ≤ K * b j)
    (r T : ℕ) (hrT : r ≤ T)
    (hsupport : ∀ j, j < T → r ≤ j → intervalWeight a z b j = 0) :
    (∑ j ∈ Finset.range T, intervalWeight a z b j • C j) ⬝ᵥ
      ((A₀ + ∑ j ∈ Finset.range r, A j)⁻¹ *ᵥ
        (∑ j ∈ Finset.range T, intervalWeight a z b j • C j)) ≤ K * (z - a) := by
  let c := intervalWeight a z b
  have hc (j : ℕ) := interval_weight_bounds a z b hb j
  have hA (j : ℕ) := bordered_principal_positive (A j) (C j) (δ j) (hblock j)
  have hsum : (∑ j ∈ Finset.range r, A j).PosSemidef := by
    simpa only [one_smul] using weighted_matrix_positive (Finset.range r) (fun _ => (1 : ℝ)) A
      (fun _ _ => zero_le_one) (fun j _ => hA j)
  have hE := h₀.add_posSemidef hsum
  have hB := weighted_matrix_positive (Finset.range T) c
    (fun j => bordered (A j) (C j) (δ j)) (fun j _ => (hc j).1) (fun j _ => hblock j)
  rw [← weighted_bordered_sum] at hB
  have hdom (x : Vec d) : x ⬝ᵥ ((∑ j ∈ Finset.range T, c j • A j) *ᵥ x) ≤
      x ⬝ᵥ ((A₀ + ∑ j ∈ Finset.range r, A j) *ᵥ x) := by
    have h := weighted_prefix_domination c A hc hA r T hrT hsupport x
    have hp : 0 ≤ x ⬝ᵥ (A₀ *ᵥ x) := by simpa only [star_trivial] using h₀.posSemidef.2 x
    rw [add_mulVec, dotProduct_add]
    have he : x ⬝ᵥ ((∑ j ∈ Finset.range r, A j) *ᵥ x) =
        ∑ j ∈ Finset.range r, x ⬝ᵥ (A j *ᵥ x) := by rw [Matrix.sum_mulVec, dotProduct_sum]
    rw [he]
    exact h.trans (le_add_of_nonneg_left hp)
  have h := dominated_block_schur _ _ _ _ hE hB hdom
  have hl : (∑ j ∈ Finset.range T, c j * δ j) ≤ K * (z - a) := by
    calc
      _ ≤ ∑ j ∈ Finset.range T, c j * (K * b j) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hδ j) (hc j).1)
      _ = K * ∑ j ∈ Finset.range T, c j * b j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (interval_weight_total_bound a z ha haz b hb T) hK
  exact h.trans hl

theorem interval_cross_energy_at_end {d : ℕ} (a z : ℝ) (ha : 0 ≤ a) (haz : a ≤ z)
    (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (A₀ : Mat d) (h₀ : A₀.PosDef)
    (A : ℕ → Mat d) (C : ℕ → Vec d) (δ : ℕ → ℝ)
    (hblock : ∀ j, (bordered (A j) (C j) (δ j)).PosSemidef)
    (K : ℝ) (hK : 0 ≤ K) (hδ : ∀ j, δ j ≤ K * b j) (T : ℕ) :
    (∑ j ∈ Finset.range T, intervalWeight a z b j • C j) ⬝ᵥ
      ((A₀ + ∑ j ∈ Finset.range (intervalEnd a z b T), A j)⁻¹ *ᵥ
        (∑ j ∈ Finset.range T, intervalWeight a z b j • C j)) ≤ K * (z - a) := by
  exact interval_cross_energy a z ha haz b hb A₀ h₀ A C δ hblock K hK hδ
    (intervalEnd a z b T) T (interval_end_le a z b T)
    (fun j hj hend => interval_weight_after_end a z b hb T j hj hend)

theorem bordered_last_nonnegative {d : ℕ} (A : Mat d) (C : Vec d) (δ : ℝ)
    (hblock : (bordered A C δ).PosSemidef) : 0 ≤ δ := by
  have h := hblock.2 (Sum.elim (0 : Vec d) (fun _ : Fin 1 => (1 : ℝ)))
  simpa only [star_trivial, bordered_quadratic, mulVec_zero, dotProduct_zero, mul_zero,
    zero_add, one_pow, mul_one] using h

theorem zero_comparison_cross {d : ℕ} (A : Mat d) (C : Vec d) (δ b K : ℝ)
    (hblock : (bordered A C δ).PosSemidef) (hb : b = 0) (hδ : δ ≤ K * b) : C = 0 := by
  have hz : δ = 0 := le_antisymm (by simpa only [hb, mul_zero] using hδ)
    (bordered_last_nonnegative A C δ hblock)
  rw [hz] at hblock
  exact zero_diagonal_cross A C hblock

theorem interval_mass_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (a z x : Ω → ℝ) (ha : Measurable a) (hz : Measurable z) (hx : Measurable x) :
    Measurable (fun ω => intervalMass (a ω) (z ω) (x ω)) :=
  measurable_const.max ((hx.min hz).sub ha)

theorem energy_prefix_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (b : ℕ → Ω → ℝ) (hb : ∀ j, Measurable (b j)) (n : ℕ) :
    Measurable (fun ω => energyPrefix (fun j => b j ω) n) :=
  Finset.measurable_sum _ (fun j _ => hb j)

theorem interval_weight_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (a z : Ω → ℝ) (b : ℕ → Ω → ℝ) (ha : Measurable a) (hz : Measurable z)
    (hb : ∀ j, Measurable (b j)) (j : ℕ) :
    Measurable (fun ω => intervalWeight (a ω) (z ω) (fun j => b j ω) j) :=
  ((interval_mass_measurable a z _ ha hz (energy_prefix_measurable b hb (j + 1))).sub
    (interval_mass_measurable a z _ ha hz (energy_prefix_measurable b hb j))).div (hb j)

theorem interval_end_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (a z : Ω → ℝ) (b : ℕ → Ω → ℝ) (ha : Measurable a) (hz : Measurable z)
    (hb : ∀ j, Measurable (b j)) (T : ℕ) :
    Measurable (fun ω => intervalEnd (a ω) (z ω) (fun j => b j ω) T) := by
  induction T with
  | zero => simpa only [intervalEnd, Finset.range_zero, Finset.sup_empty] using (measurable_const : Measurable (fun _ : Ω => (0 : ℕ)))
  | succ T ih =>
    have hnew : Measurable (fun ω => if 0 < intervalWeight (a ω) (z ω) (fun j => b j ω) T then T + 1 else 0) :=
      measurable_const.ite (measurableSet_lt measurable_const (interval_weight_measurable a z b ha hz hb T)) measurable_const
    have he : (fun ω => intervalEnd (a ω) (z ω) (fun j => b j ω) (T + 1)) =
        fun ω => max (if 0 < intervalWeight (a ω) (z ω) (fun j => b j ω) T then T + 1 else 0)
          (intervalEnd (a ω) (z ω) (fun j => b j ω) T) := by
      funext ω
      simp only [intervalEnd, Finset.range_add_one, Finset.sup_insert]
    rw [he]
    exact hnew.max ih

theorem measurable_natural_selection {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    (f : ℕ → Ω → E) (hf : ∀ n, Measurable (f n)) (T : Ω → ℕ) (hT : Measurable T) :
    Measurable (fun ω => f (T ω) ω) := by
  have h : Measurable (fun x : Ω × ℕ => f x.2 x.1) :=
    measurable_from_prod_countable_left hf
  exact h.comp (measurable_id.prodMk hT)

theorem interval_end_random_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (a z : Ω → ℝ) (b : ℕ → Ω → ℝ) (T : Ω → ℕ)
    (ha : Measurable a) (hz : Measurable z) (hb : ∀ j, Measurable (b j)) (hT : Measurable T) :
    Measurable (fun ω => intervalEnd (a ω) (z ω) (fun j => b j ω) (T ω)) := by
  exact measurable_natural_selection
    (fun n ω => intervalEnd (a ω) (z ω) (fun j => b j ω) n)
    (interval_end_measurable a z b ha hz hb) T hT

end Paper002.Moment
