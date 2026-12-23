import Paper.JointRemainder
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
namespace GramCov
open scoped BigOperators

theorem hardy_sqrt_step (x A C : ℝ) (hx : 1 ≤ x) (hC : 0 ≤ C)
    (hA : A ≤ C*(x+1)) :
    0 ≤ 2*C*(Real.sqrt (x+1)-Real.sqrt x) -
      A*(1/Real.sqrt x-1/Real.sqrt (x+1)) := by
  have hx0 : 0 < x := by linarith
  have hsx := Real.sqrt_pos.mpr hx0
  have hsy := Real.sqrt_pos.mpr (show 0 < x+1 by linarith)
  have hsqx := Real.sq_sqrt hx0.le
  have hsqy := Real.sq_sqrt (show 0 ≤ x+1 by linarith)
  have hmono : Real.sqrt x ≤ Real.sqrt (x+1) := Real.sqrt_le_sqrt (by linarith)
  have hratio : Real.sqrt (x+1) ≤ 2*Real.sqrt x := by nlinarith
  have hgap := mul_nonneg (sub_nonneg.mpr hmono)
    (mul_nonneg hC (sub_nonneg.mpr hratio))
  apply (mul_nonneg_iff_of_pos_right (mul_pos hsx hsy)).mp
  field_simp
  have he : A*(Real.sqrt (x+1)-Real.sqrt x) ≤ C*(x+1)*(Real.sqrt (x+1)-Real.sqrt x) :=
    mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr hmono)
  nlinarith [mul_nonneg (sub_nonneg.mpr hmono) (show 0 ≤ C by exact hC)]

theorem hardy_weighted_prefix (L C : ℝ) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (a : ℕ → ℝ) (hA : ∀ t : ℕ, (∑ j ∈ Finset.range t, a j^2) ≤ C*(L+t))
    (t : ℕ) :
    (∑ j ∈ Finset.range t, a j^2/Real.sqrt (L+j)) ≤
      3*C*Real.sqrt (L+t) := by
  have hs (t : ℕ) : 0 < Real.sqrt (L+t) := Real.sqrt_pos.mpr (by positivity)
  have hinv (t : ℕ) : (∑ j ∈ Finset.range t, a j^2/Real.sqrt (L+j)) ≤
      2*C*Real.sqrt (L+t)+(∑ j ∈ Finset.range t, a j^2)/Real.sqrt (L+t) := by
    induction t with
    | zero => simp; positivity
    | succ t ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hh := hardy_sqrt_step (L+t) ((∑ j ∈ Finset.range t, a j^2)+a t^2) C
        (le_trans hL (le_add_of_nonneg_right (Nat.cast_nonneg t))) hC (by simpa only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_assoc] using hA (t+1))
      push_cast
      have he : (∑ j ∈ Finset.range t, a j^2)/Real.sqrt (L+t)+a t^2/Real.sqrt (L+t) =
          ((∑ j ∈ Finset.range t, a j^2)+a t^2)/Real.sqrt (L+t) := by ring
      have hmul : 0 ≤ 2*C*(Real.sqrt (L+t+1)-Real.sqrt (L+t)) -
          ((∑ j ∈ Finset.range t, a j^2)+a t^2)*(1/Real.sqrt (L+t)-1/Real.sqrt (L+t+1)) := by
        simpa only [add_assoc] using hh
      have hh1 : ((∑ j ∈ Finset.range t, a j^2)+a t^2)*(1/Real.sqrt (L+t)-1/Real.sqrt (L+t+1)) =
          ((∑ j ∈ Finset.range t, a j^2)+a t^2)/Real.sqrt (L+t) -
          ((∑ j ∈ Finset.range t, a j^2)+a t^2)/Real.sqrt (L+t+1) := by ring
      rw [hh1] at hmul
      simp only [add_assoc] at *
      linarith
  have hh := hinv t
  have hbound := div_le_div_of_nonneg_right (hA t) (hs t).le
  have he : C*(L+t)/Real.sqrt (L+t) = C*Real.sqrt (L+t) := by
    apply (div_eq_iff (ne_of_gt (hs t))).mpr
    rw [mul_assoc, ← pow_two, Real.sq_sqrt (by positivity : 0 ≤ L+t)]
  rw [he] at hbound
  linarith

theorem hardy_sqrt_tail_step (x : ℝ) (hx : 0 < x) :
    1/((x+1)*Real.sqrt (x+1)) ≤ 2*(1/Real.sqrt x-1/Real.sqrt (x+1)) := by
  have hs := Real.sqrt_pos.mpr hx
  have ht := Real.sqrt_pos.mpr (show 0 < x+1 by linarith)
  have hxs := Real.sq_sqrt hx.le
  have hxt := Real.sq_sqrt (show 0 ≤ x+1 by linarith)
  have hm : Real.sqrt x ≤ Real.sqrt (x+1) := Real.sqrt_le_sqrt (by linarith)
  have hd : (Real.sqrt (x+1)+Real.sqrt x)*(Real.sqrt (x+1)-Real.sqrt x) = 1 := by nlinarith
  have ha : Real.sqrt x*(Real.sqrt (x+1)+Real.sqrt x) ≤ 2*(x+1) := by
    nlinarith [sq_nonneg (Real.sqrt (x+1)-Real.sqrt x)]
  have hb := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hm)
  rw [mul_assoc, hd, mul_one] at hb
  apply (mul_le_mul_right (mul_pos (mul_pos hs (by linarith : 0 < x+1)) ht)).mp
  field_simp
  nlinarith

theorem hardy_sqrt_tail (L : ℝ) (hL : 0 < L) (j N : ℕ) :
    (∑ t ∈ Finset.range N, if j < t then 1/((L+t)*Real.sqrt (L+t)) else 0) ≤
      2/Real.sqrt (L+j) := by
  have hs (t : ℕ) : 0 < Real.sqrt (L+t) := Real.sqrt_pos.mpr (by positivity)
  have hb (N : ℕ) : (∑ t ∈ Finset.range N,
      if j < t then 1/((L+t)*Real.sqrt (L+t)) else 0) ≤
      if j < N then 2*(1/Real.sqrt (L+j)-1/Real.sqrt (L+N-1)) else 0 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have he : L+((N+1:ℕ):ℝ)-1 = L+N := by push_cast; ring
      by_cases hj : j < N
      · have hj1 : j < N+1 := Nat.lt_succ_of_lt hj
        simp only [hj, hj1, ↓reduceIte] at ih ⊢
        rw [he]
        have hn : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        have ht0 := hardy_sqrt_tail_step (L+(N:ℝ)-1) (by linarith)
        have ht1 : 1/((L+N)*Real.sqrt (L+N)) ≤
            2*(1/Real.sqrt (L+(N:ℝ)-1)-1/Real.sqrt (L+N)) := by
          simpa only [sub_add_cancel] using ht0
        linarith
      · by_cases hj1 : j < N+1
        · have hje : j = N := by omega
          subst j
          simp only [Nat.lt_irrefl, hj1, ↓reduceIte, he, sub_self, mul_zero, add_zero] at ih ⊢
          exact ih
        · simp only [hj, hj1, ↓reduceIte, add_zero] at ih ⊢
          exact ih
  have hh := hb N
  by_cases hj : j < N
  · simp only [hj, ↓reduceIte] at hh
    have hn : 0 ≤ 1/Real.sqrt (L+N-1) := by positivity
    have he : 2/Real.sqrt (L+j) = 2*(1/Real.sqrt (L+j)) := by ring
    rw [he]
    linarith
  · simp only [hj, ↓reduceIte] at hh
    exact hh.trans (by positivity)

theorem hardy_weighted_cauchy (L : ℝ) (hL : 0 < L) (a b : ℕ → ℝ) (t : ℕ) :
    (∑ j ∈ Finset.range t, a j*b j)^2 ≤
      (∑ j ∈ Finset.range t, a j^2/Real.sqrt (L+j)) *
      (∑ j ∈ Finset.range t, b j^2*Real.sqrt (L+j)) := by
  let u := fun j : ℕ => a j/Real.sqrt (Real.sqrt (L+j))
  let v := fun j : ℕ => b j*Real.sqrt (Real.sqrt (L+j))
  have hs (j : ℕ) : 0 < Real.sqrt (Real.sqrt (L+j)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have he (j : ℕ) : u j*v j = a j*b j := by dsimp [u,v]; field_simp
  have hu (j : ℕ) : u j^2 = a j^2/Real.sqrt (L+j) := by
    dsimp [u]; rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hv (j : ℕ) : v j^2 = b j^2*Real.sqrt (L+j) := by
    dsimp [v]; rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t) u v
  simpa only [he, hu, hv] using hh

theorem hardy_row_bound (L C : ℝ) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (a b : ℕ → ℝ) (hA : ∀ t : ℕ, (∑ j ∈ Finset.range t, a j^2) ≤ C*(L+t))
    (t : ℕ) :
    (∑ j ∈ Finset.range t, a j*b j)^2/(L+t)^2 ≤
      3*C*(∑ j ∈ Finset.range t, b j^2*Real.sqrt (L+j))/((L+t)*Real.sqrt (L+t)) := by
  have hx : 0 < L+t := by positivity
  have hs := Real.sqrt_pos.mpr hx
  have hh := (hardy_weighted_cauchy L (by linarith) a b t).trans
    (mul_le_mul_of_nonneg_right (hardy_weighted_prefix L C hL hC a hA t)
      (Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))))
  calc
    _ ≤ (3*C*Real.sqrt (L+t)*(∑ j ∈ Finset.range t, b j^2*Real.sqrt (L+j)))/(L+t)^2 :=
      div_le_div_of_nonneg_right hh (sq_nonneg _)
    _ = _ := by
      field_simp
      nlinarith [Real.sq_sqrt hx.le]

theorem triangular_hardy_sum (L : ℝ) (b : ℕ → ℝ) (N : ℕ) :
    (∑ t ∈ Finset.range N, (∑ j ∈ Finset.range t, b j^2*Real.sqrt (L+j))/((L+t)*Real.sqrt (L+t))) =
      ∑ j ∈ Finset.range N, b j^2*Real.sqrt (L+j) *
        (∑ t ∈ Finset.range N, if j < t then 1/((L+t)*Real.sqrt (L+t)) else 0) := by
  have he (t : ℕ) (ht : t ∈ Finset.range N) :
      (∑ j ∈ Finset.range t, b j^2*Real.sqrt (L+j))/((L+t)*Real.sqrt (L+t)) =
      ∑ j ∈ Finset.range N,
        if j < t then (b j^2*Real.sqrt (L+j))/((L+t)*Real.sqrt (L+t)) else 0 := by
    rw [Finset.sum_div]
    calc
      _ = ∑ j ∈ Finset.range t,
        if j < t then (b j^2*Real.sqrt (L+j))/((L+t)*Real.sqrt (L+t)) else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          simp only [Finset.mem_range.mp hj, ↓reduceIte]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (Finset.mem_range.mp ht).le)
        intro j hj hjt
        simp only [Finset.mem_range] at hjt
        simp only [hjt, ↓reduceIte]
  rw [Finset.sum_congr rfl he, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : j < t <;> simp only [h, ↓reduceIte, mul_zero, div_eq_mul_inv, one_mul]

theorem finite_hardy_energy (L C : ℝ) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (a b : ℕ → ℝ) (hA : ∀ t : ℕ, (∑ j ∈ Finset.range t, a j^2) ≤ C*(L+t))
    (N : ℕ) :
    (∑ t ∈ Finset.range N, (∑ j ∈ Finset.range t, a j*b j)^2/(L+t)^2) ≤
      6*C*(∑ j ∈ Finset.range N, b j^2) := by
  calc
    _ ≤ ∑ t ∈ Finset.range N,
      3*C*(∑ j ∈ Finset.range t, b j^2*Real.sqrt (L+j))/((L+t)*Real.sqrt (L+t)) :=
        Finset.sum_le_sum (fun t _ => hardy_row_bound L C hL hC a b hA t)
    _ = 3*C*(∑ t ∈ Finset.range N,
      (∑ j ∈ Finset.range t, b j^2*Real.sqrt (L+j))/((L+t)*Real.sqrt (L+t))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        ring
    _ = 3*C*(∑ j ∈ Finset.range N, b j^2*Real.sqrt (L+j) *
        (∑ t ∈ Finset.range N, if j < t then 1/((L+t)*Real.sqrt (L+t)) else 0)) := by
          rw [triangular_hardy_sum]
    _ ≤ 3*C*(∑ j ∈ Finset.range N, b j^2*Real.sqrt (L+j)*(2/Real.sqrt (L+j))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hardy_sqrt_tail L (by linarith) j N)
        (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by
      have he (j : ℕ) : b j^2*Real.sqrt (L+j)*(2/Real.sqrt (L+j)) = 2*b j^2 := by
        have hs : 0 < Real.sqrt (L+j) := Real.sqrt_pos.mpr (by positivity)
        field_simp
      simp only [he, ← Finset.mul_sum]
      ring

theorem infinite_hardy_energy (L C : ℝ) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (a b : ℕ → ℝ) (hA : ∀ t : ℕ, (∑ j ∈ Finset.range t, a j^2) ≤ C*(L+t))
    (hb : Summable (fun j => b j^2)) :
    Summable (fun t : ℕ => (∑ j ∈ Finset.range t, a j*b j)^2/(L+t)^2) ∧
      (∑' t : ℕ, (∑ j ∈ Finset.range t, a j*b j)^2/(L+t)^2) ≤
        6*C*(∑' j : ℕ, b j^2) := by
  have hn (t : ℕ) : 0 ≤ (∑ j ∈ Finset.range t, a j*b j)^2/(L+t)^2 := by positivity
  have hbound (N : ℕ) : (∑ t ∈ Finset.range N, (∑ j ∈ Finset.range t, a j*b j)^2/(L+t)^2) ≤
      6*C*(∑' j : ℕ, b j^2) :=
    (finite_hardy_energy L C hL hC a b hA N).trans
      (mul_le_mul_of_nonneg_left (hb.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)) (by positivity))
  have hs := summable_of_sum_range_le hn hbound
  exact ⟨hs, hs.tsum_le_of_sum_range_le hbound⟩

theorem first_perturbation_action_bound {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : E →L[ℝ] F) (u d : ℕ → E) (e : E) (δ K : ℝ)
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (he : ‖e‖ ≤ δ) (hR : ‖R‖ ≤ K) (t : ℕ) :
    ‖R (∑ j ∈ Finset.range t, (inner ℝ (d j) e) • u j)‖ ≤
      K*δ*(∑ j ∈ Finset.range t, ‖u j‖*‖d j‖) := by
  have hsum : ‖∑ j ∈ Finset.range t, (inner ℝ (d j) e) • u j‖ ≤
      δ*(∑ j ∈ Finset.range t, ‖u j‖*‖d j‖) := by
    calc
      _ ≤ ∑ j ∈ Finset.range t, ‖(inner ℝ (d j) e) • u j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range t, δ*(‖u j‖*‖d j‖) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_smul]
        have hh := (show ‖inner ℝ (d j) e‖ ≤ ‖d j‖*‖e‖ from norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
        calc
          _ ≤ (‖d j‖*δ)*‖u j‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
          _ = _ := by ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  calc
    _ ≤ ‖R‖*‖∑ j ∈ Finset.range t, (inner ℝ (d j) e) • u j‖ := R.le_opNorm _
    _ ≤ K*(δ*(∑ j ∈ Finset.range t, ‖u j‖*‖d j‖)) :=
      mul_le_mul hR hsum (norm_nonneg _) hK
    _ = _ := by ring

theorem finite_first_perturbation_energy {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : ℕ → E →L[ℝ] F) (u d e : ℕ → E) (L C K δ : ℝ)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hA : ∀ t : ℕ, (∑ j ∈ Finset.range t, ‖u j‖^2) ≤ C*(L+t))
    (he : ∀ t, ‖e t‖ ≤ δ) (hR : ∀ t : ℕ, ‖R t‖ ≤ K/(L+t)) (N : ℕ) :
    (∑ t ∈ Finset.range N,
      ‖R t (∑ j ∈ Finset.range t, (inner ℝ (d j) (e t)) • u j)‖^2) ≤
      6*C*K^2*δ^2*(∑ j ∈ Finset.range N, ‖d j‖^2) := by
  have ht (t : ℕ) : ‖R t (∑ j ∈ Finset.range t, (inner ℝ (d j) (e t)) • u j)‖^2 ≤
      K^2*δ^2*((∑ j ∈ Finset.range t, ‖u j‖*‖d j‖)^2/(L+t)^2) := by
    have hh := first_perturbation_action_bound (R t) u d (e t) δ (K/(L+t))
      hδ (by positivity) (he t) (hR t) t
    have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
    convert hs using 1 <;> simp only [div_eq_mul_inv, mul_pow, inv_pow] <;> ring
  calc
    _ ≤ ∑ t ∈ Finset.range N, K^2*δ^2*((∑ j ∈ Finset.range t, ‖u j‖*‖d j‖)^2/(L+t)^2) :=
      Finset.sum_le_sum (fun t _ => ht t)
    _ = K^2*δ^2*(∑ t ∈ Finset.range N, (∑ j ∈ Finset.range t, ‖u j‖*‖d j‖)^2/(L+t)^2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ K^2*δ^2*(6*C*(∑ j ∈ Finset.range N, ‖d j‖^2)) :=
      mul_le_mul_of_nonneg_left (finite_hardy_energy L C hL hC (fun j => ‖u j‖) (fun j => ‖d j‖) hA N)
        (by positivity)
    _ = _ := by ring

end GramCov
