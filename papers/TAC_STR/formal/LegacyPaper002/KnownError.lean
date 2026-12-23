import LegacyPaper002.FirFilters

set_option autoImplicit false
open Matrix MeasureTheory Set
namespace Paper002.Moment

noncomputable def knownError (κ C a : ℝ) (lev : ℕ → ℝ) : ℕ → ℝ
  | 0 => C
  | n+1 => κ*knownError κ C a lev n+C*(lev n)^a

theorem known_error_nonnegative (κ C a : ℝ) (lev : ℕ → ℝ)
    (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hlev : ∀ n, 0 ≤ lev n) (n : ℕ) : 0 ≤ knownError κ C a lev n := by
  induction n with
  | zero => exact hC
  | succ n ih => exact add_nonneg (mul_nonneg hκ ih) (mul_nonneg hC (Real.rpow_nonneg (hlev n) _))

theorem known_error_dominates (κ C a : ℝ) (lev e : ℕ → ℝ) (T : WithTop ℕ)
    (hκ : 0 ≤ κ) (hz : e 0 ≤ C)
    (hstep : ∀ n : ℕ, (n+1:ℕ) < T → e (n+1) ≤ κ*e n+C*(lev n)^a)
    (n : ℕ) (hn : (n:WithTop ℕ) < T) : e n ≤ knownError κ C a lev n := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    apply (hstep n hn).trans
    exact add_le_add_right (mul_le_mul_of_nonneg_left (ih (lt_trans (by exact_mod_cast Nat.lt_succ_self n) hn)) hκ) _

theorem contraction_square_bound (κ z f : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    (κ*z+f)^2 ≤ κ*z^2+f^2/(1-κ) := by
  have hd : 0 < 1-κ := sub_pos.mpr hκ1
  apply (mul_le_mul_iff_left₀ hd).mp
  have hh := mul_nonneg hκ (sq_nonneg ((1-κ)*z-f))
  calc
    (κ*z+f)^2*(1-κ) ≤ κ*z^2*(1-κ)+f^2 := by nlinarith
    _ = (κ*z^2+f^2/(1-κ))*(1-κ) := by field_simp <;> ring

theorem known_error_square_step (κ C a : ℝ) (lev : ℕ → ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1) (hlev : ∀ n, 0 ≤ lev n) (n : ℕ) :
    (knownError κ C a lev (n+1))^2 ≤ κ*(knownError κ C a lev n)^2+
      C^2/(1-κ)*(lev n)^(2*a) := by
  have hp := contraction_square_bound κ (knownError κ C a lev n) (C*(lev n)^a) hκ hκ1
  have he : ((lev n)^a)^2=(lev n)^(2*a) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (hlev n)]
    congr 1;ring
  simpa only [knownError,mul_pow,he,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hp

theorem known_error_energy_prefix (κ C a : ℝ) (lev : ℕ → ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1) (hlev : ∀ n, 0 ≤ lev n) (n : ℕ) :
    (knownError κ C a lev n)^2+(1-κ)*∑ j ∈ Finset.range n, (knownError κ C a lev j)^2 ≤
      C^2+(C^2/(1-κ))*∑ j ∈ Finset.range n, (lev j)^(2*a) := by
  induction n with
  | zero => simp only [knownError,Finset.sum_range_zero,mul_zero,add_zero,le_refl]
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have hh := known_error_square_step κ C a lev hκ hκ1 hlev n
    nlinarith

theorem known_error_energy (κ C a : ℝ) (lev : ℕ → ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1) (hlev : ∀ n, 0 ≤ lev n)
    (hsum : Summable (fun n => (lev n)^(2*a))) :
    Summable (fun n => (knownError κ C a lev n)^2) ∧
      (∑' n, (knownError κ C a lev n)^2) ≤
        C^2/(1-κ)+C^2/(1-κ)^2*(∑' n, (lev n)^(2*a)) := by
  have hd : 0 < 1-κ := sub_pos.mpr hκ1
  have hb (n : ℕ) : (∑ j ∈ Finset.range n, (knownError κ C a lev j)^2) ≤
      C^2/(1-κ)+C^2/(1-κ)^2*(∑' j, (lev j)^(2*a)) := by
    have he := known_error_energy_prefix κ C a lev hκ hκ1 hlev n
    have hp := hsum.sum_le_tsum (Finset.range n) (fun j _ => Real.rpow_nonneg (hlev j) _)
    have hQ : 0 ≤ C^2/(1-κ) := div_nonneg (sq_nonneg _) hd.le
    have hbound : (1-κ)*(∑ j ∈ Finset.range n, (knownError κ C a lev j)^2) ≤
        C^2+C^2/(1-κ)*(∑' j, (lev j)^(2*a)) := by
      nlinarith [sq_nonneg (knownError κ C a lev n),mul_le_mul_of_nonneg_left hp hQ]
    have hh : (∑ j ∈ Finset.range n, (knownError κ C a lev j)^2) ≤
        (C^2+C^2/(1-κ)*(∑' j, (lev j)^(2*a)))/(1-κ) :=
      (le_div_iff₀ hd).mpr (by simpa only [mul_comm] using hbound)
    apply hh.trans_eq
    field_simp <;> ring
  exact ⟨summable_of_sum_range_le (fun n => sq_nonneg _) hb,
    Real.tsum_le_of_sum_range_le (fun n => sq_nonneg _) hb⟩

theorem known_error_measurable {Ω : Type*} [MeasurableSpace Ω]
    (κ C a : ℝ) (lev : ℕ → Ω → ℝ) (hlev : ∀ n, Measurable (lev n)) (n : ℕ) :
    Measurable (fun ω => knownError κ C a (fun j => lev j ω) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (measurable_const.mul ih).add (measurable_const.mul ((hlev n).pow_const a))

end Paper002.Moment
