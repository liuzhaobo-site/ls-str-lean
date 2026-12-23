import Paper.MartingaleLinear
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.BlockLower

def dyadicTime (N j : ℕ) : ℕ := 2 ^ j * N

theorem dyadic_time_succ (N j : ℕ) : dyadicTime N (j + 1) = 2 * dyadicTime N j := by
  simp only [dyadicTime, pow_succ]
  ring

def blockMass (e : ℕ → ℝ) (N j : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico ((3 * dyadicTime N j + 1) / 2) (dyadicTime N (j + 1) + 1), e t

theorem dyadic_time_positive (N j : ℕ) (hN : 0 < N) : 0 < dyadicTime N j := by
  exact Nat.mul_pos (pow_pos (by decide) j) hN

theorem dyadic_time_initial_le (N j : ℕ) : N ≤ dyadicTime N j := by
  have hp : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  simpa only [one_mul] using Nat.mul_le_mul_right N hp

theorem actual_block_mass_prefix (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t)
    (N : ℕ) (hN : 0 < N) (n : ℕ) :
    (∑ j ∈ Finset.range n, blockMass e N j) ≤
      ∑ t ∈ Finset.Ico (N + 1) (dyadicTime N n + 1), e t := by
  induction n with
  | zero => simp [dyadicTime]
  | succ n ih =>
    have hp := dyadic_time_positive N n hN
    have hnext := dyadic_time_succ N n
    have hlow : N + 1 ≤ dyadicTime N n + 1 := Nat.succ_le_succ (dyadic_time_initial_le N n)
    have hstep : dyadicTime N n + 1 ≤ dyadicTime N (n + 1) + 1 := by omega
    have hstart : dyadicTime N n + 1 ≤ (3 * dyadicTime N n + 1) / 2 := by omega
    have hsub : Finset.Ico ((3 * dyadicTime N n + 1) / 2) (dyadicTime N (n + 1) + 1) ⊆
        Finset.Ico (dyadicTime N n + 1) (dyadicTime N (n + 1) + 1) := by
      intro t ht
      simp only [Finset.mem_Ico] at ht ⊢
      omega
    have hm : blockMass e N n ≤
        ∑ t ∈ Finset.Ico (dyadicTime N n + 1) (dyadicTime N (n + 1) + 1), e t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => he t)
    rw [Finset.sum_range_succ]
    exact (add_le_add ih hm).trans_eq (Finset.sum_Ico_consecutive e hlow hstep)

theorem actual_blocks_below_energy (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t)
    (N : ℕ) (hN : 0 < N) (n T : ℕ) (hT : dyadicTime N n < T) :
    (∑ j ∈ Finset.range n, blockMass e N j) ≤ ∑ t ∈ Finset.range T, e t := by
  apply (actual_block_mass_prefix e he N hN n).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht
    have ht := (Finset.mem_Ico.mp ht).2
    exact Finset.mem_range.mpr (by omega)
  · exact fun t _ _ => he t

theorem actual_energy_lower_at_completed_blocks (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t)
    (N : ℕ) (hN : 0 < N) (c R : ℝ)
    (hblock : ∀ n, c * n - R ≤ ∑ j ∈ Finset.range n, blockMass e N j)
    (n T : ℕ) (hT : dyadicTime N n < T) :
    c * n - R ≤ ∑ t ∈ Finset.range T, e t :=
  (hblock n).trans (actual_blocks_below_energy e he N hN n T hT)

theorem actual_completed_block_index (N T : ℕ) (hN : 0 < N) (hT : N < T) :
    ∃ n : ℕ, dyadicTime N n < T ∧ T ≤ dyadicTime N (n + 1) := by
  let q := (T - 1) / N
  have hq : 0 < q := (Nat.div_pos (by omega : N ≤ T - 1) hN)
  let n := Nat.log 2 q
  have hl : 2 ^ n ≤ q := Nat.pow_log_le_self 2 (Nat.ne_of_gt hq)
  have hu : q < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by decide) q
  have hlo : 2 ^ n * N ≤ T - 1 :=
    (Nat.mul_le_mul_right N hl).trans (Nat.div_mul_le_self (T - 1) N)
  have hup : T - 1 < 2 ^ (n + 1) * N := (Nat.div_lt_iff_lt_mul hN).mp hu
  exact ⟨n, by dsimp [dyadicTime]; omega, by dsimp [dyadicTime]; omega⟩

theorem completed_block_log_clock (N T n : ℕ) (H B : ℝ)
    (hH : 0 < H) (hB : 0 ≤ B) (hN : (N : ℝ) ≤ B * H)
    (hT : T ≤ dyadicTime N (n + 1)) :
    Real.log (1 + (T : ℝ) / H) ≤ Real.log (1 + B) + ((n : ℝ) + 1) * Real.log 2 := by
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
  have ht : (T : ℝ) ≤ (2 : ℝ) ^ (n + 1) * (N : ℝ) := by
    exact_mod_cast hT
  have hn := mul_le_mul_of_nonneg_left hN (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 1))
  have hdiv : (T : ℝ) / H ≤ (2 : ℝ) ^ (n + 1) * B := (div_le_iff₀ hH).mpr (by nlinarith)
  have hfactor : 1 + (T : ℝ) / H ≤ (1 + B) * (2 : ℝ) ^ (n + 1) := by nlinarith
  have hlog := Real.log_le_log (by positivity : 0 < 1 + (T : ℝ) / H) hfactor
  rw [Real.log_mul (by positivity : 1 + B ≠ 0) (by positivity : (2 : ℝ) ^ (n + 1) ≠ 0), Real.log_pow] at hlog
  simpa only [Nat.cast_add, Nat.cast_one] using hlog

theorem actual_energy_log_lower (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t)
    (N : ℕ) (hN : 0 < N) (c R H B : ℝ) (hc : 0 ≤ c) (hR : 0 ≤ R)
    (hH : 0 < H) (hB : 0 ≤ B) (hNH : (N : ℝ) ≤ B * H)
    (hblock : ∀ n, c * n - R ≤ ∑ j ∈ Finset.range n, blockMass e N j) (T : ℕ) :
    c / Real.log 2 * Real.log (1 + (T : ℝ) / H) -
      (R + c + c / Real.log 2 * Real.log (1 + B)) ≤ ∑ t ∈ Finset.range T, e t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : 0 ≤ c / Real.log 2 := div_nonneg hc hlog2.le
  by_cases hT : T ≤ N
  · have ht : (T : ℝ) ≤ B * H := (by exact_mod_cast hT : (T : ℝ) ≤ N).trans hNH
    have hdiv : (T : ℝ) / H ≤ B := (div_le_iff₀ hH).mpr (by simpa only [mul_comm] using ht)
    have hl := Real.log_le_log (by positivity : 0 < 1 + (T : ℝ) / H) (add_le_add_left hdiv 1)
    have hm := mul_le_mul_of_nonneg_left hl hcoef
    have hsum : 0 ≤ ∑ t ∈ Finset.range T, e t := Finset.sum_nonneg fun t _ => he t
    linarith
  · obtain ⟨n, hn, hnT⟩ := actual_completed_block_index N T hN (Nat.lt_of_not_ge hT)
    have hl := completed_block_log_clock N T n H B hH hB hNH hnT
    have hm := mul_le_mul_of_nonneg_left hl hcoef
    have hid : c / Real.log 2 * (Real.log (1 + B) + ((n : ℝ) + 1) * Real.log 2) =
        c / Real.log 2 * Real.log (1 + B) + c * n + c := by
      field_simp
      ring
    rw [hid] at hm
    have henergy := actual_energy_lower_at_completed_blocks e he N hN c R hblock n T hn
    linarith

theorem dyadic_base_ceiling (C H : ℝ) (hC : 0 < C) (hH : 1 ≤ H) :
    0 < ⌈C * H⌉₊ ∧ (⌈C * H⌉₊ : ℝ) ≤ (C + 1) * H := by
  have hH0 : 0 < H := lt_of_lt_of_le zero_lt_one hH
  refine ⟨Nat.ceil_pos.mpr (mul_pos hC hH0), ?_⟩
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hC.le hH0.le)
  nlinarith

theorem dyadic_base_ceiling_measurable {Ω : Type*} (m : MeasurableSpace Ω)
    (H : Ω → ℝ) (hH : Measurable[m] H) (C : ℝ) :
    Measurable[m] (fun ω => ⌈C * H ω⌉₊) := (measurable_const.mul hH).nat_ceil

theorem block_start_is_source_ceiling (M : ℕ) (hM : 0 < M) :
    ⌈(3 : ℝ) * (M : ℝ) / 2⌉₊ = (3 * M + 1) / 2 := by
  let k := (3 * M + 1) / 2
  have hk : 0 < k := by dsimp [k]; omega
  apply (Nat.ceil_eq_iff (Nat.ne_of_gt hk)).mpr
  have hlow : 2 * (k - 1) < 3 * M := by dsimp [k]; omega
  have hupp : 3 * M ≤ 2 * k := by dsimp [k]; omega
  constructor
  · have ht : (2 : ℝ) * ((k - 1 : ℕ) : ℝ) < 3 * (M : ℝ) := by exact_mod_cast hlow
    linarith
  · have ht : (3 : ℝ) * (M : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hupp
    linarith

end GramCov.BlockLower
