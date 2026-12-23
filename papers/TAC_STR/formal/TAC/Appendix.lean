import LegacyPaper002.DyadicPartition
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false
open Matrix Finset
open scoped Matrix
noncomputable section
namespace TAC.Appendix

variable {d : ℕ}
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def weight (S : Mat d) (A : ℕ → Mat d) (j i : ℕ) : Mat d :=
  if i ≤ j then S * (A j)⁻¹ else 0

def increment (A : ℕ → Mat d) : ℕ → Mat d
  | 0 => A 0
  | i+1 => A (i+1) - A i

theorem increment_sum (A : ℕ → Mat d) (j : ℕ) :
    ∑ i ∈ range (j+1), increment A i = A j := by
  induction j with
  | zero => simp [increment]
  | succ j ih => rw [sum_range_succ, ih, increment, add_sub_cancel]

variable (S : Mat d) (A : ℕ → Mat d)

theorem trace_identity {h a b T : ℕ} (hS : Sᵀ * S = A h)
    (ha : (A a).PosDef) (hb : (A b).PosDef) (hab : a ≤ b) (hbT : b ≤ T) :
    ∑ i ∈ range (T+1), trace (weight S A a i * increment A i * (weight S A b i)ᵀ) =
      trace (A h * (A b)⁻¹) := by
  have ht : (A b)ᵀ = A b := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hb.isHermitian.eq
  have hu := (Matrix.isUnit_iff_isUnit_det (A a)).mp ha.isUnit
  calc
    _ = ∑ i ∈ range (a+1), trace (weight S A a i * increment A i * (weight S A b i)ᵀ) := by
      symm
      refine sum_subset (range_mono (by omega)) ?_
      intro i _ hi
      rw [mem_range] at hi
      simp [weight, show ¬ i ≤ a by omega]
    _ = ∑ i ∈ range (a+1), trace (S * (A a)⁻¹ * increment A i * (S * (A b)⁻¹)ᵀ) := by
      refine sum_congr rfl ?_
      intro i hi
      rw [mem_range] at hi
      simp [weight, show i ≤ a by omega, show i ≤ b by omega]
    _ = _ := by
      rw [← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, increment_sum,
        Matrix.mul_assoc S (A a)⁻¹, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one,
        transpose_mul, transpose_nonsing_inv, ht, ← Matrix.mul_assoc, trace_mul_cycle, hS]

theorem trace_initial {h : ℕ} (hS : Sᵀ * S = A h) (ha : (A h).PosDef) :
    ∑ i ∈ range (h+1), trace (weight S A h i * increment A i * (weight S A h i)ᵀ) =
      (d : ℝ) := by
  rw [trace_identity S A hS ha ha le_rfl le_rfl,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit),
    trace_one, Fintype.card_fin]

theorem trace_drop {h a b : ℕ} (hS : Sᵀ * S = A h)
    (hA : ∀ j, (A j).PosDef) (hab : a ≤ b) :
    ∑ i ∈ range (b+1), trace ((weight S A b i - weight S A a i) *
      increment A i * (weight S A b i - weight S A a i)ᵀ) =
      trace (A h * (A a)⁻¹) - trace (A h * (A b)⁻¹) := by
  have hs (j : ℕ) : (A j)ᵀ = A j := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (hA j).isHermitian.eq
  have hi (i : ℕ) : (increment A i)ᵀ = increment A i := by
    cases i <;> simp [increment, hs]
  have hc (i : ℕ) : trace (weight S A b i * increment A i * (weight S A a i)ᵀ) =
      trace (weight S A a i * increment A i * (weight S A b i)ᵀ) := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hi, Matrix.mul_assoc]
  simp only [transpose_sub, sub_mul, mul_sub, trace_sub, hc, sum_sub_distrib]
  rw [trace_identity S A hS (hA b) (hA b) le_rfl le_rfl,
    trace_identity S A hS (hA a) (hA b) hab le_rfl,
    trace_identity S A hS (hA a) (hA a) le_rfl hab]
  ring

theorem normal_weights (M : ℕ → Mat d) (t : ℕ) (X : ℕ → Fin d → ℝ)
    (x : Fin d → ℝ) (h0 : A 0 = M 0) (ht : (A t).PosDef)
    (hx : M t *ᵥ x = ∑ i ∈ range t, X (i+1)) :
    ∑ i ∈ range t, weight S A t (i+1) *ᵥ
      (X (i+1) + (increment A (i+1) - increment M (i+1)) *ᵥ x) = S *ᵥ x := by
  have he (j : ℕ) : ∑ i ∈ range j, (increment A (i+1) - increment M (i+1)) =
      A j - M j := by
    induction j with
    | zero => simp [h0]
    | succ j ih => rw [sum_range_succ, ih, increment, increment]; abel
  calc
    _ = ∑ i ∈ range t, (S * (A t)⁻¹) *ᵥ
      (X (i+1) + (increment A (i+1) - increment M (i+1)) *ᵥ x) := by
        refine sum_congr rfl ?_
        intro i hi
        simp [weight, Nat.succ_le_of_lt (mem_range.mp hi)]
    _ = _ := by
        rw [← Matrix.mulVec_sum, sum_add_distrib, ← hx, ← Matrix.sum_mulVec, he,
          Matrix.sub_mulVec, add_sub_cancel, Matrix.mulVec_mulVec, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ht.isUnit), Matrix.mul_one]

open Paper002.Moment Filter
variable (D : ℝ) (f : ℕ → ℝ)

-- f(j) is the trace drop from the starting time h to time h+j.
def firstAt (T : ℕ) (u : ℝ) : ℕ :=
  Nat.find (show ∃ j, u ≤ f j ∨ j = T from ⟨T, Or.inr rfl⟩)

def chain (t k : ℕ) : ℕ := firstAt f t (dyadicApprox D (f t) k)

theorem firstAt_spec (T : ℕ) (u : ℝ) (hu : u ≤ f T) :
    firstAt f T u ≤ T ∧ u ≤ f (firstAt f T u) := by
  unfold firstAt
  refine ⟨Nat.find_min' _ (Or.inr rfl), ?_⟩
  exact (Nat.find_spec (show ∃ j, u ≤ f j ∨ j = T from ⟨T, Or.inr rfl⟩)).elim id
    (fun e => e.symm ▸ hu)

theorem chain_step (t k : ℕ) (hD : 0 ≤ D) (hf : Monotone f) (ht : 0 ≤ f t)
    (hb : f t ≤ D) :
    chain D f t k ≤ chain D f t (k+1) ∧ chain D f t (k+1) ≤ t ∧
    f (chain D f t (k+1)) - f (chain D f t k) ≤ D / (2:ℝ)^k := by
  have b := dyadic_approx_bounds D (f t) hD ht hb k
  have c := dyadic_approx_bounds D (f t) hD ht hb (k+1)
  have a := firstAt_spec f t _ b.2.1
  have e := firstAt_spec f t _ c.2.1
  unfold chain
  refine ⟨Nat.find_min' _ (Or.inl ((dyadic_approx_increasing D (f t) hD k).trans e.2)),
    e.1, ?_⟩
  exact (sub_le_sub (hf e.1) a.2).trans b.2.2

theorem chain_end (t : ℕ) (hD : 0 ≤ D) (hf : StrictMono f) (ht : 0 ≤ f t)
    (hb : f t ≤ D) : ∀ᶠ k in atTop, chain D f t k = t := by
  cases t with
  | zero =>
    exact Eventually.of_forall fun k => Nat.eq_zero_of_le_zero
      (firstAt_spec f 0 _ (dyadic_approx_bounds D (f 0) hD ht hb k).2.1).1
  | succ t =>
    filter_upwards [(dyadic_approx_tendsto D (f (t+1)) hD ht hb).eventually
      (lt_mem_nhds (hf (Nat.lt_succ_self t)))] with k hk
    have he := firstAt_spec f (t+1) _ (dyadic_approx_bounds D (f (t+1)) hD ht hb k).2.1
    exact le_antisymm he.1 (Nat.succ_le_of_lt (hf.lt_iff_lt.mp (lt_of_lt_of_le hk he.2)))


theorem firstAt_measurable {Ω : Type*} [MeasurableSpace Ω] (F : ℕ → Ω → ℝ)
    (hf : ∀ i, Measurable (F i)) (T : ℕ) (u : ℝ) :
    Measurable (fun ω => firstAt (fun i => F i ω) T u) := by
  refine measurable_find (p := fun ω j => u ≤ F j ω ∨ j = T)
    (fun _ => ⟨T, Or.inr rfl⟩) ?_
  intro k
  by_cases e : k = T
  · simp [e]
  · simpa [e] using measurableSet_le (measurable_const (a := u)) (hf k)

theorem firstAt_stable (t T : ℕ) (ht : t ≤ T) (u : ℝ) (hu : u ≤ f t) :
    firstAt f t u = firstAt f T u := by
  have hs := firstAt_spec f t u hu
  have hl : firstAt f T u ≤ firstAt f t u := Nat.find_min' _ (Or.inl hs.2)
  refine le_antisymm ?_ hl
  have he : u ≤ f (firstAt f T u) ∨ firstAt f T u = T := Nat.find_spec (show ∃ j, u ≤ f j ∨ j = T from ⟨T, Or.inr rfl⟩)
  rcases he with he|he
  · exact Nat.find_min' _ (Or.inl he)
  · exact (hs.1.trans ht).trans he.ge

def pairAt (T k j : ℕ) : ℕ × ℕ :=
  (firstAt f T (cellLeft D k (j/2)), firstAt f T (cellLeft D (k+1) j))

theorem pair_cover (t T k : ℕ) (hD : 0 ≤ D) (ht : t ≤ T)
    (hf : 0 ≤ f t) (hb : f t ≤ D) :
    ∃ j : Fin (2^(k+1)), pairAt D f T k j.val = (chain D f t k, chain D f t (k+1)) := by
  refine ⟨⟨dyadicIndex D (f t) (k+1), dyadic_index_bound _ _ _⟩, ?_⟩
  have e : dyadicIndex D (f t) (k+1) / 2 = dyadicIndex D (f t) k := by
    rw [dyadicIndex]
    split_ifs <;> omega
  unfold pairAt chain
  rw [e, firstAt_stable f t T ht _ (dyadic_approx_bounds D (f t) hD hf hb k).2.1,
    firstAt_stable f t T ht _ (dyadic_approx_bounds D (f t) hD hf hb (k+1)).2.1]
  rfl

theorem chain_telescope {E : Type*} [AddCommGroup E] (Y : ℕ → E) (t : ℕ)
    (hD : 0 ≤ D) (hf : StrictMono f) (h0 : f 0 = 0) (hb : f t ≤ D) :
    ∀ᶠ N in atTop, Y t = Y 0 + ∑ k ∈ range N,
      (Y (chain D f t (k+1)) - Y (chain D f t k)) := by
  have hz : chain D f t 0 = 0 := by
    unfold chain
    rw [dyadic_approx_zero]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (Or.inl h0.ge))
  filter_upwards [chain_end D f t hD hf (h0.ge.trans (hf.monotone (Nat.zero_le _))) hb]
    with N hN
  rw [sum_range_sub (fun k => Y (chain D f t k)), hz, hN, add_sub_cancel]

theorem absorb (s L C K : ℝ) (hs : 2 < s) (hL : 0 ≤ L)
    (hk : K ≤ (1 - (2:ℝ) ^ (1/s - 1/2)) / 2)
    (h : L ≤ (C + K*L) * ∑' k : ℕ, (2:ℝ) ^ ((k:ℝ)*(1/s - 1/2))) :
    L ≤ 2*C / (1 - (2:ℝ) ^ (1/s - 1/2)) := by
  have hr := dyadic_ratio_properties s hs
  have he (k : ℕ) : (2:ℝ) ^ ((k:ℝ)*(1/s - 1/2)) = ((2:ℝ) ^ (1/s - 1/2)) ^ k := by
    rw [mul_comm, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  simp only [he, tsum_geometric_of_lt_one hr.1.le hr.2, ← div_eq_mul_inv,
    le_div_iff₀ (sub_pos.mpr hr.2)] at h ⊢
  nlinarith [mul_le_mul_of_nonneg_right hk hL]

end TAC.Appendix
