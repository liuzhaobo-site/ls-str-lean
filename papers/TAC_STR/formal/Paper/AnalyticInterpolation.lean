import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace GramCov
open Polynomial Metric Complex
open scoped BigOperators

theorem resolvent_interpolant_quotient (s : Finset ℂ) (ζ : ℂ)
    (hζ : ζ ∉ s) :
    Lagrange.interpolate s id (fun z => (ζ-z)⁻¹) =
      C (((Lagrange.nodal s id).eval ζ)⁻¹) *
        (Lagrange.nodal s id /ₘ (X - C ζ)) := by
  classical
  let P := Lagrange.nodal s id
  have hP : P.eval ζ ≠ 0 := Lagrange.eval_nodal_not_at_node (by
    intro i hi he; exact hζ (he ▸ hi))
  apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq s
    (Lagrange.degree_interpolate_lt _ (Function.injective_id.injOn))
  · calc
      (C ((P.eval ζ)⁻¹) * (P /ₘ (X-C ζ))).degree ≤ (P /ₘ (X-C ζ)).degree := by
        exact (degree_mul_le _ _).trans (by
          rw [degree_C (inv_ne_zero hP), zero_add])
      _ < P.degree := degree_divByMonic_lt P (monic_X_sub_C ζ)
        (Lagrange.nodal_ne_zero) (by simp)
      _ = ↑s.card := Lagrange.degree_nodal
  · intro z hz
    have hi : (Lagrange.interpolate s id (fun z => (ζ-z)⁻¹)).eval z = (ζ-z)⁻¹ := by
      simpa only [id_eq] using Lagrange.eval_interpolate_at_node (fun z => (ζ-z)⁻¹) Function.injective_id.injOn hz
    rw [hi]
    have he := congrArg (Polynomial.eval z) (P.modByMonic_add_div (monic_X_sub_C ζ))
    have hpz : P.eval z = 0 := Lagrange.eval_nodal_at_node (v := id) hz
    rw [modByMonic_X_sub_C_eq_C_eval] at he
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, hpz] at he
    have hsub : ζ-z ≠ 0 := sub_ne_zero.mpr (fun he => hζ (he ▸ hz))
    simp only [eval_mul, eval_C]
    change (ζ-z)⁻¹ = (P.eval ζ)⁻¹ * (P /ₘ (X-C ζ)).eval z
    field_simp [hP, hsub]
    linear_combination he

theorem nodal_coeff_bound (s : Finset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) (n : ℕ) :
    ‖(Lagrange.nodal s id).coeff n‖ ≤ (2:ℝ)^s.card := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp [Lagrange.nodal, coeff_one]; split_ifs <;> norm_num
  | @insert a s ha ih =>
    rw [Lagrange.nodal_insert_eq_nodal ha, Finset.card_insert_of_notMem ha, pow_succ]
    have has : ‖a‖ ≤ 1 := hs a (Finset.mem_insert_self a s)
    have hss : ∀ z ∈ s, ‖z‖ ≤ 1 := fun z hz => hs z (Finset.mem_insert_of_mem hz)
    cases n with
    | zero =>
      simp only [id_eq, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, norm_neg, norm_mul]
      exact (mul_le_mul has (ih hss 0) (norm_nonneg _) (by norm_num)).trans (by nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤2) s.card])
    | succ n =>
      simp only [id_eq, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      calc
        ‖(Lagrange.nodal s id).coeff n - a*(Lagrange.nodal s id).coeff (n+1)‖ ≤
          ‖(Lagrange.nodal s id).coeff n‖ + ‖a‖*‖(Lagrange.nodal s id).coeff (n+1)‖ := by
            simpa only [norm_mul] using norm_sub_le ((Lagrange.nodal s id).coeff n) (a*(Lagrange.nodal s id).coeff (n+1))
        _ ≤ (2:ℝ)^s.card + 1*(2:ℝ)^s.card := by
          gcongr
          exact ih hss n
          exact ih hss (n+1)
        _ = (2:ℝ)^s.card*2 := by ring

theorem nodal_circle_lower (s : Finset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1)
    (r : ℝ) (hr : 1 < r) (ζ : ℂ) (hζ : ‖ζ‖ = r) :
    (r-1)^s.card ≤ ‖(Lagrange.nodal s id).eval ζ‖ := by
  rw [Lagrange.eval_nodal, norm_prod]
  calc
    (r-1)^s.card = ∏ _z ∈ s, (r-1) := by simp
    _ ≤ ∏ z ∈ s, ‖ζ-id z‖ := by
      apply Finset.prod_le_prod (fun _ _ => sub_nonneg.mpr hr.le)
      intro z hz
      have h := norm_sub_norm_le ζ z
      dsimp
      rw [hζ] at h
      linarith [hs z hz]

theorem nodal_quotient_coeff_bound (s : Finset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1)
    (r : ℝ) (hr : 1 < r) (ζ : ℂ) (hζ : ‖ζ‖ = r) (n : ℕ) :
    ‖(Lagrange.nodal s id /ₘ (X-C ζ)).coeff n‖ ≤
      ((s.card+1 : ℕ):ℝ) * r^s.card * 2^s.card := by
  classical
  rw [coeff_divByMonic_X_sub_C, Lagrange.natDegree_nodal]
  calc
    ‖∑ i ∈ Finset.Icc (n+1) s.card, ζ^(i-(n+1)) * (Lagrange.nodal s id).coeff i‖ ≤
        ∑ i ∈ Finset.Icc (n+1) s.card, ‖ζ^(i-(n+1)) * (Lagrange.nodal s id).coeff i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.Icc (n+1) s.card, r^s.card * 2^s.card := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_pow, hζ]
      apply mul_le_mul _ (nodal_coeff_bound s hs i) (norm_nonneg _) (by positivity)
      exact pow_le_pow_right₀ hr.le (le_trans (Nat.sub_le i _) (Finset.mem_Icc.mp hi).2)
    _ = ((Finset.Icc (n+1) s.card).card:ℝ) * (r^s.card * 2^s.card) := by simp
    _ ≤ ((s.card+1:ℕ):ℝ) * (r^s.card * 2^s.card) := by
      gcongr
      rw [Nat.card_Icc]
      exact Nat.sub_le _ _
    _ = _ := by ring

theorem resolvent_interpolant_coeff_bound (s : Finset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1)
    (r : ℝ) (hr : 1 < r) (ζ : ℂ) (hζ : ‖ζ‖ = r) (n : ℕ) :
    ‖(Lagrange.interpolate s id (fun z => (ζ-z)⁻¹)).coeff n‖ ≤
      (((s.card+1:ℕ):ℝ) * r^s.card * 2^s.card) / (r-1)^s.card := by
  have hnot : ζ ∉ s := fun h => by linarith [hs ζ h]
  rw [resolvent_interpolant_quotient s ζ hnot, coeff_C_mul, norm_mul, norm_inv]
  rw [mul_comm, ← div_eq_mul_inv]
  exact div_le_div₀ (by positivity) (nodal_quotient_coeff_bound s hs r hr ζ hζ n)
    (pow_pos (sub_pos.mpr hr) _) (nodal_circle_lower s hs r hr ζ hζ)

theorem circle_integral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (c : ℂ) (r : ℝ) (hf : ∀ i ∈ s, CircleIntegrable (f i) c r) :
    (∮ z in C(c,r), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∮ z in C(c,r), f i z := by
  unfold circleIntegral
  simp_rw [Finset.smul_sum]
  exact intervalIntegral.integral_finset_sum (fun i hi => (hf i hi).out)

theorem interpolant_coefficient_cauchy (s : Finset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1)
    (T : ℂ → ℂ) (r : ℝ) (hr : 1 < r)
    (hT : DifferentiableOn ℂ T (closedBall 0 r)) (n : ℕ) :
    (Lagrange.interpolate s id T).coeff n =
      (2*Real.pi*I:ℂ)⁻¹ * ∮ ζ in C(0,r),
        T ζ * (Lagrange.interpolate s id (fun z => (ζ-z)⁻¹)).coeff n := by
  classical
  have hnot : ∀ ζ ∈ sphere (0:ℂ) r, ∀ z ∈ s, ζ-z ≠ 0 := by
    intro ζ hζ z hz he
    have heq : ‖ζ‖ = r := by simpa [mem_sphere, dist_zero_right] using hζ
    have : ζ = z := sub_eq_zero.mp he
    rw [this] at heq
    linarith [hs z hz]
  have hcont : ContinuousOn T (sphere (0:ℂ) r) := hT.continuousOn.mono sphere_subset_closedBall
  have hint : ∀ z ∈ s, CircleIntegrable
      (fun ζ => ((Lagrange.basis s id z).coeff n) * ((ζ-z)⁻¹*T ζ)) 0 r := by
    intro z hz
    apply ContinuousOn.circleIntegrable (by linarith : 0 ≤ r)
    apply continuousOn_const.mul
    exact ((continuousOn_id.sub continuousOn_const).inv₀ (fun ζ hζ => hnot ζ hζ z hz)).mul hcont
  have hfun : (fun ζ => T ζ * (Lagrange.interpolate s id (fun z => (ζ-z)⁻¹)).coeff n) =
      fun ζ => ∑ z ∈ s, ((Lagrange.basis s id z).coeff n) * ((ζ-z)⁻¹*T ζ) := by
    funext ζ
    simp only [Lagrange.interpolate_apply, finset_sum_coeff, coeff_C_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    ring
  rw [hfun, circle_integral_finset_sum s _ 0 r hint, Finset.mul_sum]
  simp only [Lagrange.interpolate_apply, finset_sum_coeff, coeff_C_mul]
  apply Finset.sum_congr rfl
  intro z hz
  rw [circleIntegral.integral_const_mul]
  have hzball : z ∈ ball (0:ℂ) r := by
    simp only [mem_ball, dist_zero_right]
    exact (hs z hz).trans_lt hr
  have hc := hT.circleIntegral_sub_inv_smul hzball
  simp only [smul_eq_mul] at hc
  rw [hc]
  have hπ : (2*Real.pi*I:ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp

theorem interpolant_coeff_uniform (s : Finset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1)
    (T : ℂ → ℂ) (r : ℝ) (hr : 1 < r)
    (hT : DifferentiableOn ℂ T (closedBall 0 r))
    (B : ℝ) (hB : 0 ≤ B) (hTB : ∀ ζ ∈ sphere (0:ℂ) r, ‖T ζ‖ ≤ B) (n : ℕ) :
    ‖(Lagrange.interpolate s id T).coeff n‖ ≤
      r * (B * ((((s.card+1:ℕ):ℝ) * r^s.card * 2^s.card) / (r-1)^s.card)) := by
  rw [interpolant_coefficient_cauchy s hs T r hr hT n]
  change ‖(2*Real.pi*I:ℂ)⁻¹ • (∮ ζ in C(0,r),
    T ζ * (Lagrange.interpolate s id (fun z => (ζ-z)⁻¹)).coeff n)‖ ≤ _
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by linarith)
  intro ζ hζ
  have hζn : ‖ζ‖ = r := by simpa [mem_sphere, dist_zero_right] using hζ
  rw [norm_mul]
  exact mul_le_mul (hTB ζ hζ) (resolvent_interpolant_coeff_bound s hs r hr ζ hζn n)
    (norm_nonneg _) hB

theorem analytic_interpolant_coeff_uniform (s : Finset ℂ)
    (hs : ∀ z ∈ s, ‖z‖ ≤ 1) (T : ℂ → ℂ) (R r : ℝ)
    (hr : 1 < r) (hrR : r < R) (hT : DifferentiableOn ℂ T (ball 0 R))
    (B : ℝ) (hB : 0 ≤ B) (hTB : ∀ ζ ∈ sphere (0:ℂ) r, ‖T ζ‖ ≤ B) (n : ℕ) :
    ‖(Lagrange.interpolate s id T).coeff n‖ ≤
      r * (B * ((((s.card+1:ℕ):ℝ) * r^s.card * 2^s.card) / (r-1)^s.card)) := by
  exact interpolant_coeff_uniform s hs T r hr
    (hT.mono (closedBall_subset_ball hrR)) B hB hTB n

end GramCov
