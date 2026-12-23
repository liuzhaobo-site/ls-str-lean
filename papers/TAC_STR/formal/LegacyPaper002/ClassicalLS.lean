import LegacyPaper002.RLS
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

namespace Paper002

open Matrix

noncomputable def coordinateSquare {d : ℕ} (x : Vec d) : ℝ :=
  ∑ i, x i ^ 2

noncomputable def matrixAbsSum {d : ℕ} (S : Mat d) : ℝ :=
  ∑ i, ∑ j, |S i j|

noncomputable def prefixSquareMax {d : ℕ} (φ : ℕ → Vec d) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max (prefixSquareMax φ n) (coordinateSquare (φ n))

noncomputable def regressorEnergy {d : ℕ} (φ : ℕ → Vec d) (n : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range n, coordinateSquare (φ j)

theorem coordinate_square_euclidean {d : ℕ} (x : Vec d) :
    coordinateSquare x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [coordinateSquare, Real.norm_eq_abs, sq_abs]

theorem information_quadratic {d : ℕ} (S₀ : Mat d) (φ : ℕ → Vec d)
    (n : ℕ) (x : Vec d) :
    x ⬝ᵥ (information S₀ φ n *ᵥ x) =
      x ⬝ᵥ (S₀ *ᵥ x) + ∑ j ∈ Finset.range n, (φ j ⬝ᵥ x) ^ 2 := by
  induction n with
  | zero => simp [information]
  | succ n ih =>
    rw [information_successor]
    simp only [informationNext, Matrix.add_mulVec, dotProduct_add, outer_action,
      dotProduct_smul, ih, Finset.sum_range_succ, smul_eq_mul]
    rw [dotProduct_comm x (φ n)]
    ring

theorem inverse_quadratic_antitone {d : ℕ} (A B : Mat d)
    (hA : A.PosDef) (hB : B.PosDef)
    (hAB : ∀ v : Vec d, v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)) (x : Vec d) :
    x ⬝ᵥ (B⁻¹ *ᵥ x) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := by
  have hp := hA.posSemidef.2 (A⁻¹ *ᵥ x - B⁻¹ *ᵥ x)
  have hs := symmetric_action A (A⁻¹ *ᵥ x) (B⁻¹ *ᵥ x) hA
  have hb := hAB (B⁻¹ *ᵥ x)
  rw [inverse_action A x hA] at hs
  rw [inverse_action B x hB] at hb
  simp only [star_trivial, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
    inverse_action A x hA, hs] at hp
  rw [dotProduct_comm x (B⁻¹ *ᵥ x), dotProduct_comm x (A⁻¹ *ᵥ x)]
  linarith

theorem leverage_initial_bound {d : ℕ} (S₀ : Mat d) (φ : ℕ → Vec d)
    (hS : S₀.PosDef) (n : ℕ) :
    leverage (information S₀ φ n) (φ n) ≤ leverage S₀ (φ n) := by
  apply inverse_quadratic_antitone S₀ (information S₀ φ n) hS
    (information_positive_all S₀ φ hS n)
  intro x
  rw [information_quadratic]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem quadratic_coordinate_bound {d : ℕ} (S : Mat d) (x : Vec d) :
    x ⬝ᵥ (S *ᵥ x) ≤ matrixAbsSum S * coordinateSquare x := by
  have hpair (i j : Fin d) : |x i * x j| ≤ coordinateSquare x := by
    have hi : x i ^ 2 ≤ coordinateSquare x :=
      Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ i)
    have hj : x j ^ 2 ≤ coordinateSquare x :=
      Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ j)
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (x i - x j), sq_nonneg (x i + x j)]
  change (∑ i, x i * ∑ j, S i j * x j) ≤ _
  simp only [matrixAbsSum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  calc
    x i * (S i j * x j) ≤ |x i * (S i j * x j)| := le_abs_self _
    _ = |S i j| * |x i * x j| := by rw [show x i * (S i j * x j) = S i j * (x i * x j) by ring, abs_mul]
    _ ≤ |S i j| * coordinateSquare x := mul_le_mul_of_nonneg_left (hpair i j) (abs_nonneg _)

theorem rls_leverage_coordinate_bound {d : ℕ} (S₀ : Mat d) (φ : ℕ → Vec d)
    (hS : S₀.PosDef) (n : ℕ) :
    leverage (information S₀ φ n) (φ n) ≤ matrixAbsSum S₀⁻¹ * coordinateSquare (φ n) := by
  exact (leverage_initial_bound S₀ φ hS n).trans (quadratic_coordinate_bound S₀⁻¹ (φ n))

theorem weighted_loss_to_loss (ε h : ℕ → ℝ) (n : ℕ) (M : ℝ)
    (hh : ∀ j < n, 0 ≤ h j) (hM : ∀ j < n, h j ≤ M) :
    (∑ j ∈ Finset.range n, ε j ^ 2) ≤
      (1 + M) * ∑ j ∈ Finset.range n, ε j ^ 2 / (1 + h j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hjn := Finset.mem_range.mp hj
  have hd : 0 < 1 + h j := by linarith [hh j hjn]
  calc
    ε j ^ 2 = (1 + h j) * (ε j ^ 2 / (1 + h j)) := by field_simp
    _ ≤ (1 + M) * (ε j ^ 2 / (1 + h j)) := by
      exact mul_le_mul_of_nonneg_right (by linarith [hM j hjn]) (div_nonneg (sq_nonneg _) hd.le)

theorem rls_prefix_loss_bound {d : ℕ} (S₀ : Mat d) (φ : ℕ → Vec d)
    (ε : ℕ → ℝ) (hS : S₀.PosDef) (n : ℕ) (M : ℝ)
    (hM : ∀ j < n, coordinateSquare (φ j) ≤ M) :
    (∑ j ∈ Finset.range n, ε j ^ 2) ≤
      (1 + matrixAbsSum S₀⁻¹ * M) *
        ∑ j ∈ Finset.range n, ε j ^ 2 / (1 + leverage (information S₀ φ j) (φ j)) := by
  apply weighted_loss_to_loss
  · intro j _
    exact leverage_nonnegative _ _ (information_positive_all S₀ φ hS j)
  · intro j hj
    exact (rls_leverage_coordinate_bound S₀ φ hS j).trans
      (mul_le_mul_of_nonneg_left (hM j hj) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))

theorem prefix_max_nonnegative {d : ℕ} (φ : ℕ → Vec d) (n : ℕ) :
    0 ≤ prefixSquareMax φ n := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

theorem coordinate_le_prefix_max {d : ℕ} (φ : ℕ → Vec d) (n j : ℕ) (hj : j < n) :
    coordinateSquare (φ j) ≤ prefixSquareMax φ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact (ih h).trans (le_max_left _ _)
    · exact le_max_right _ _

theorem prefix_max_le_iff {d : ℕ} (φ : ℕ → Vec d) (n : ℕ) (K : ℝ) :
    prefixSquareMax φ n ≤ K ↔ 0 ≤ K ∧ ∀ j < n, coordinateSquare (φ j) ≤ K := by
  constructor
  · intro h
    exact ⟨(prefix_max_nonnegative φ n).trans h, fun j hj => (coordinate_le_prefix_max φ n j hj).trans h⟩
  · rintro ⟨hK, hφ⟩
    induction n with
    | zero => exact hK
    | succ n ih =>
      exact max_le (ih fun j hj => hφ j (Nat.lt.step hj)) (hφ n (Nat.lt_succ_self n))

open Filter Asymptotics

theorem log_power_absorption (a b : ℝ) (hab : a < b) :
    (fun x : ℝ => x ^ a * Real.log x) =o[atTop] (fun x : ℝ => x ^ b) := by
  have h := (isBigO_refl (fun x : ℝ => x ^ a) atTop).mul_isLittleO
    (isLittleO_log_rpow_atTop (sub_pos.mpr hab))
  apply h.congr' Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_add hx]
  congr 1
  ring

theorem log_absorption_along (l : Filter ℕ) (a b : ℝ) (hab : a < b)
    (hl : Tendsto (fun n : ℕ => (n : ℝ)) l atTop) :
    (fun n : ℕ => (n : ℝ) ^ a * Real.log n) =o[l] (fun n : ℕ => (n : ℝ) ^ b) :=
  (log_power_absorption a b hab).comp_tendsto hl

theorem rls_loss_rate {d : ℕ} (S₀ : Mat d) (φ : ℕ → Vec d) (ε : ℕ → ℝ)
    (hS : S₀.PosDef) (l : Filter ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hl : Tendsto (fun n : ℕ => (n : ℝ)) l atTop)
    (hmax : prefixSquareMax φ =O[l] (fun n : ℕ => (n : ℝ) ^ a))
    (hweighted : (fun n => ∑ j ∈ Finset.range n,
      ε j ^ 2 / (1 + leverage (information S₀ φ j) (φ j))) =O[l] (fun n : ℕ => Real.log n)) :
    (fun n => ∑ j ∈ Finset.range n, ε j ^ 2) =o[l] (fun n : ℕ => (n : ℝ) ^ b) := by
  have hC : 0 ≤ matrixAbsSum S₀⁻¹ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hone : (fun _ : ℕ => (1 : ℝ)) =O[l] (fun n : ℕ => (n : ℝ) ^ a) := by
    apply IsBigO.of_bound 1
    filter_upwards [hl.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
    simpa only [norm_one, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a)]
      using Real.one_le_rpow hn ha
  have hfactor := hone.add (hmax.const_mul_left (matrixAbsSum S₀⁻¹))
  have hproduct := hfactor.mul hweighted
  have hbound : (fun n => ∑ j ∈ Finset.range n, ε j ^ 2) =O[l]
      (fun n => (1 + matrixAbsSum S₀⁻¹ * prefixSquareMax φ n) *
        ∑ j ∈ Finset.range n, ε j ^ 2 / (1 + leverage (information S₀ φ j) (φ j))) := by
    apply isBigO_of_le
    intro n
    have hW : 0 ≤ ∑ j ∈ Finset.range n, ε j ^ 2 / (1 + leverage (information S₀ φ j) (φ j)) := by
      apply Finset.sum_nonneg
      intro j _
      exact div_nonneg (sq_nonneg _) (denominator_positive _ _ (information_positive_all S₀ φ hS j)).le
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg
        (add_nonneg zero_le_one (mul_nonneg hC (prefix_max_nonnegative φ n))) hW)]
    exact rls_prefix_loss_bound S₀ φ ε hS n (prefixSquareMax φ n) (coordinate_le_prefix_max φ n)
  exact (hbound.trans hproduct).trans_isLittleO (log_absorption_along l a b hab hl)

theorem separated_gain_condition (r gainError : ℕ → ℝ) (l : Filter ℕ) (η : ℝ)
    (hη : 0 < η) (hr : Tendsto r l atTop) (hgain : ∀ᶠ n in l, η ≤ |gainError n|) :
    Tendsto (fun n => Real.sqrt (Real.log (r n)) * |gainError n|) l atTop := by
  have hroot : Tendsto (fun n => Real.sqrt (Real.log (r n))) l atTop := by
    simpa only [Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (Real.tendsto_log_atTop.comp hr)
  apply tendsto_atTop_mono' l _ (Tendsto.const_mul_atTop' hη hroot)
  filter_upwards [hgain] with n hn
  calc
    η * Real.sqrt (Real.log (r n)) ≤ |gainError n| * Real.sqrt (Real.log (r n)) :=
      mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)
    _ = _ := mul_comm _ _

theorem log_of_linear_energy (r : ℕ → ℝ) (l : Filter ℕ) (c : ℝ) (hc : 1 ≤ c)
    (hr0 : ∀ᶠ n in l, 0 ≤ r n)
    (hr : r =O[l] (fun n : ℕ => (n : ℝ)))
    (hl : Tendsto (fun n : ℕ => (n : ℝ)) l atTop) :
    (fun n => Real.log (c + r n)) =O[l] (fun n : ℕ => Real.log n) := by
  obtain ⟨C, hC, hbound⟩ := hr.exists_pos
  have hcC : 0 < c + C := by linarith
  have hlogC : 0 ≤ Real.log (c + C) := Real.log_nonneg (by linarith)
  apply IsBigO.of_bound (Real.log (c + C) + 1)
  filter_upwards [hr0, hbound.bound, hl.eventually (eventually_ge_atTop (Real.exp 1))] with n hn0 hn hnlarge
  have hn1 : (1 : ℝ) ≤ n := (Real.one_le_exp (by norm_num)).trans hnlarge
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  have hlogn : 1 ≤ Real.log (n : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hnlarge
  have hrn : r n ≤ C * n := by
    have hn' : |r n| ≤ C * (n : ℝ) := by simpa only [Real.norm_eq_abs, abs_of_nonneg hnpos.le] using hn
    exact (le_abs_self _).trans hn'
  have hlogr : 0 ≤ Real.log (c + r n) := Real.log_nonneg (by linarith)
  have hlin : c + r n ≤ (c + C) * n := by
    have := mul_le_mul_of_nonneg_left hn1 (show 0 ≤ c by linarith)
    nlinarith
  have hlog := Real.log_le_log (show 0 < c + r n by linarith) hlin
  rw [Real.log_mul hcC.ne' hnpos.ne'] at hlog
  rw [Real.norm_of_nonneg hlogr, Real.norm_of_nonneg (by linarith : 0 ≤ Real.log (n : ℝ))]
  nlinarith

theorem rls_bounded_prefix_loss {d : ℕ} (S₀ : Mat d) (φ : ℕ → Vec d)
    (ε : ℕ → ℝ) (hS : S₀.PosDef) (n : ℕ) (M K : ℝ)
    (henergy : (∑ j ∈ Finset.range n, coordinateSquare (φ j)) ≤ M)
    (hweighted : (∑ j ∈ Finset.range n,
      ε j ^ 2 / (1 + leverage (information S₀ φ j) (φ j))) ≤ K) :
    (∑ j ∈ Finset.range n, ε j ^ 2) ≤ (1 + matrixAbsSum S₀⁻¹ * M) * K := by
  have hφ (j : ℕ) (hj : j < n) : coordinateSquare (φ j) ≤ M := by
    apply le_trans _ henergy
    exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr hj)
  have hM : 0 ≤ M := (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans henergy
  have hC : 0 ≤ matrixAbsSum S₀⁻¹ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact (rls_prefix_loss_bound S₀ φ ε hS n M hφ).trans
    (mul_le_mul_of_nonneg_left hweighted (add_nonneg zero_le_one (mul_nonneg hC hM)))

theorem regressor_energy_monotone {d : ℕ} (φ : ℕ → Vec d) :
    Monotone (regressorEnergy φ) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [regressorEnergy, Finset.sum_range_succ]
  have h : 0 ≤ coordinateSquare (φ n) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem regressor_energy_dichotomy {d : ℕ} (φ : ℕ → Vec d) :
    BddAbove (Set.range (regressorEnergy φ)) ∨ Tendsto (regressorEnergy φ) atTop atTop := by
  by_cases h : BddAbove (Set.range (regressorEnergy φ))
  · exact Or.inl h
  · exact Or.inr (tendsto_atTop_atTop_of_monotone' (regressor_energy_monotone φ) h)

theorem rls_endpoint_loss_rate {d : ℕ} (S₀ : Mat d) (φ : ℕ → Vec d) (ε : ℕ → ℝ)
    (hS : S₀.PosDef) (l : Filter ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hl : Tendsto (fun n : ℕ => (n : ℝ)) l atTop)
    (hlinear : regressorEnergy φ =O[l] (fun n : ℕ => (n : ℝ)))
    (hmax : prefixSquareMax φ =O[l] (fun n : ℕ => (n : ℝ) ^ a))
    (hweighted : (fun n => ∑ j ∈ Finset.range n,
      ε j ^ 2 / (1 + leverage (information S₀ φ j) (φ j))) =O[l]
      (fun n => Real.log (Real.exp 1 + regressorEnergy φ n))) :
    (fun n => ∑ j ∈ Finset.range n, ε j ^ 2) =o[l] (fun n : ℕ => (n : ℝ) ^ b) := by
  have hr0 : ∀ᶠ n in l, 0 ≤ regressorEnergy φ n := Filter.Eventually.of_forall fun n => by
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hlog := log_of_linear_energy (regressorEnergy φ) l (Real.exp 1)
    (Real.one_le_exp (by norm_num)) hr0 hlinear hl
  exact rls_loss_rate S₀ φ ε hS l a b ha hab hl hmax (hweighted.trans hlog)

theorem rls_bad_endpoint_loss_rate {d : ℕ} (S₀ : Mat d) (φ : ℕ → Vec d) (ε : ℕ → ℝ)
    (hS : S₀.PosDef) (l : Filter ℕ) (γ₀ γ : ℝ) (hγ₀ : 0 ≤ γ₀) (hγ : γ₀ < γ)
    (hl : Tendsto (fun n : ℕ => (n : ℝ)) l atTop)
    (hlinear : regressorEnergy φ =O[l] (fun n : ℕ => (n : ℝ)))
    (hguoMax : ∀ δ : ℝ, 0 < δ → prefixSquareMax φ =O[l]
      (fun n : ℕ => (n : ℝ) ^ (γ₀ + δ)))
    (hweighted : (fun n => ∑ j ∈ Finset.range n,
      ε j ^ 2 / (1 + leverage (information S₀ φ j) (φ j))) =O[l]
      (fun n => Real.log (Real.exp 1 + regressorEnergy φ n))) :
    (fun n => ∑ j ∈ Finset.range n, ε j ^ 2) =o[l] (fun n : ℕ => (n : ℝ) ^ γ) := by
  have hδ : 0 < (γ - γ₀) / 2 := by linarith
  exact rls_endpoint_loss_rate S₀ φ ε hS l (γ₀ + (γ - γ₀) / 2) γ
    (by linarith) (by linarith) hl hlinear (hguoMax _ hδ) hweighted

theorem rls_energy_log_rate {d : ℕ} (S₀ : Mat d) (φ estimate : ℕ → Vec d) (truth : Vec d)
    (hS : S₀.PosDef) (l : Filter ℕ)
    (hl : Tendsto (fun n : ℕ => (n : ℝ)) l atTop)
    (hlinear : regressorEnergy φ =O[l] (fun n : ℕ => (n : ℝ)))
    (hguo : (fun n => energy (information S₀ φ n) (estimate n - truth) + coordinateSquare (estimate n)) =O[l]
      (fun n => Real.log (Real.exp 1 + regressorEnergy φ n))) :
    (fun n => energy (information S₀ φ n) (estimate n - truth)) =O[l] (fun n : ℕ => Real.log n) := by
  have hV (n : ℕ) : 0 ≤ energy (information S₀ φ n) (estimate n - truth) := by
    exact (information_positive_all S₀ φ hS n).posSemidef.2 _
  have hE (n : ℕ) : 0 ≤ coordinateSquare (estimate n) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpart : (fun n => energy (information S₀ φ n) (estimate n - truth)) =O[l]
      (fun n => energy (information S₀ φ n) (estimate n - truth) + coordinateSquare (estimate n)) := by
    apply isBigO_of_le
    intro n
    rw [Real.norm_of_nonneg (hV n), Real.norm_of_nonneg (add_nonneg (hV n) (hE n))]
    exact le_add_of_nonneg_right (hE n)
  have hr0 : ∀ᶠ n in l, 0 ≤ regressorEnergy φ n := Filter.Eventually.of_forall fun n =>
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact (hpart.trans hguo).trans (log_of_linear_energy (regressorEnergy φ) l (Real.exp 1)
    (Real.one_le_exp (by norm_num)) hr0 hlinear hl)

end Paper002
