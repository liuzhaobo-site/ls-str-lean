import Paper.LSProbability
import LegacyPaper002.TerminalMoment

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.AuxiliaryScore

theorem scaled_mixed_power (p R x y : ℝ) (hp : 2 < p) (hR : 0 < R) :
    R ^ 2 * (|x| ^ (p-2) * y ^ 2) ≤ |x| ^ p + R ^ p * |y| ^ p := by
  have hm := Paper002.Moment.mixed_power_bound (|x|/R) |y| (p-2) 2
    (div_nonneg (abs_nonneg _) hR.le) (abs_nonneg _) (by linarith) (by norm_num)
  rw [show p-2+2=p by ring, Real.div_rpow (abs_nonneg _) hR.le,
    Real.div_rpow (abs_nonneg _) hR.le, Real.rpow_two, sq_abs] at hm
  have hpow : R ^ p = R ^ (p-2) * R ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hR]
    congr 1
    ring
  have hz : R ^ (p-2) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hz2 : R ^ p ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hh := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hR.le p)
  have hl : R ^ p * (|x| ^ (p-2) / R ^ (p-2) * y ^ 2) =
      R ^ 2 * (|x| ^ (p-2) * y ^ 2) := by
    rw [hpow]
    field_simp
  have hr : R ^ p * (|x| ^ p / R ^ p + |y| ^ p) = |x| ^ p + R ^ p * |y| ^ p := by
    field_simp
  simpa only [hl, hr] using hh

theorem integrated_scaled_mixed_power {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (p R : ℝ) (hp : 2 < p) (hR : 0 < R)
    (U X : Ω → ℝ) (hU : MemLp U (ENNReal.ofReal p) μ) (hX : MemLp X (ENNReal.ofReal p) μ) :
    R ^ 2 * (∫ ω, |U ω| ^ (p-2) * X ω ^ 2 ∂μ) ≤
      (∫ ω, |U ω| ^ p ∂μ) + R ^ p * (∫ ω, |X ω| ^ p ∂μ) := by
  have hquad : Integrable (fun ω => |U ω| ^ (p-2) * X ω ^ 2) μ := by
    have hm := Paper002.Moment.mixed_power_integrable (μ := μ) (q := p-2) (r := 2)
      (by linarith) (by norm_num) (U := U) (X := X) (by simpa using hU) (by simpa using hX)
    simpa only [Real.rpow_two, sq_abs] using hm
  have hUi := Paper002.Moment.absolute_power_integrable (μ := μ) (by linarith : 0 < p) hU
  have hXi := Paper002.Moment.absolute_power_integrable (μ := μ) (by linarith : 0 < p) hX
  have hh := integral_mono_ae (hquad.const_mul (R^2)) (hUi.add (hXi.const_mul (R^p)))
    (ae_of_all μ fun ω => scaled_mixed_power p R (U ω) (X ω) hp hR)
  rw [integral_const_mul] at hh
  simp only [Pi.add_apply] at hh
  rw [integral_add hUi (hXi.const_mul (R^p)), integral_const_mul] at hh
  exact hh

theorem finite_martingale_scaled_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (f : ℕ → Ω → ℝ)
    (p R B : ℝ) (hp : 2 < p) (hR : 0 < R) (hB : 0 ≤ B)
    (hf : Martingale f F μ) (hLp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ)
    (hzero : ∀ ω, f 0 ω = 0) (N : ℕ)
    (hscale : 2 * taylorConstant p * ((N : ℝ)+1) ≤ R ^ 2)
    (hbound : ∀ j < N, (∫ ω, |increment f j ω| ^ p ∂μ) ≤ B) :
    (∫ ω, |f N ω| ^ p ∂μ) ≤
      2 * taylorConstant p * (R ^ (p-2)+1) * ((N : ℝ)+1) * B := by
  classical
  let A : ℕ → ℝ := fun n => ∫ ω, |f n ω| ^ p ∂μ
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range (N+1)) A (by simp)
  have hiN : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hM : 0 ≤ A i := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hC : 0 < taylorConstant p := taylor_constant_pos p hp
  have hpow : R ^ p = R ^ 2 * R ^ (p-2) := by
    rw [← Real.rpow_two, ← Real.rpow_add hR]
    congr 1
    ring
  have ht : A i ≤ taylorConstant p * ∑ j ∈ Finset.range i,
      ((∫ ω, |f j ω| ^ (p-2) * increment f j ω ^ 2 ∂μ) + ∫ ω, |increment f j ω| ^ p ∂μ) := by
    have ht := terminal_taylor_sum hp hf hLp i
    simpa only [hzero, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), integral_zero, zero_add] using ht
  let G := A i + (R ^ p + R ^ 2) * B
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hj (j : ℕ) (hji : j ∈ Finset.range i) :
      R ^ 2 * ((∫ ω, |f j ω| ^ (p-2) * increment f j ω ^ 2 ∂μ) +
        ∫ ω, |increment f j ω| ^ p ∂μ) ≤ G := by
    have hjN : j < N := (Finset.mem_range.mp hji).trans_le hiN
    have hm : A j ≤ A i := hmax j (Finset.mem_range.mpr (by omega))
    have hb := hbound j hjN
    have hq := integrated_scaled_mixed_power μ p R hp hR (f j) (increment f j)
      (hLp j) ((hLp (j+1)).sub (hLp j))
    have h1 := mul_le_mul_of_nonneg_left hb (sq_nonneg R)
    have h2 := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hR.le p)
    dsimp only [G, A] at hm ⊢
    nlinarith
  have hs := Finset.sum_le_sum hj
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have hid : (i : ℝ) ≤ (N : ℝ)+1 := by exact_mod_cast (by omega : i ≤ N+1)
  have hs' := hs.trans (mul_le_mul_of_nonneg_right hid hG)
  have hm := mul_le_mul_of_nonneg_left ht (sq_nonneg R)
  have hs'' := mul_le_mul_of_nonneg_left hs' hC.le
  have hsc := mul_le_mul_of_nonneg_right hscale hM
  have hfin : R ^ 2 * A i ≤ R ^ 2 *
      (2 * taylorConstant p * (R ^ (p-2)+1) * ((N : ℝ)+1) * B) := by
    dsimp only [G] at hs''
    rw [hpow] at hs''
    nlinarith
  have hAi := (mul_le_mul_left (sq_pos_of_pos hR)).mp hfin
  exact (hmax N (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans hAi

theorem square_root_clock_power (p A D : ℝ) (hp : 2 < p) (hA : 0 < A) (hD : 1 ≤ D) :
    ((A * Real.sqrt D) ^ (p-2) + 1) * D ≤ (A ^ (p-2)+1) * D ^ (p/2) := by
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have he : (Real.sqrt D) ^ (p-2) * D = D ^ (p/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hD0]
    calc
      _ = D ^ ((1/2 : ℝ)*(p-2)) * D ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = D ^ ((1/2 : ℝ)*(p-2)+1) := (Real.rpow_add (by linarith : 0 < D) _ _).symm
      _ = D ^ (p/2) := by congr 1; ring
  have hd : D ≤ D ^ (p/2) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD (by linarith : (1 : ℝ) ≤ p/2)
  rw [Real.mul_rpow hA.le (Real.sqrt_nonneg D)]
  calc
    _ = A ^ (p-2) * ((Real.sqrt D) ^ (p-2) * D) + D := by ring
    _ = A ^ (p-2) * D ^ (p/2) + D := by rw [he]
    _ ≤ A ^ (p-2) * D ^ (p/2) + D ^ (p/2) := add_le_add_left hd _
    _ = _ := by ring

theorem finite_martingale_power_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (f : ℕ → Ω → ℝ)
    (p B : ℝ) (hp : 2 < p) (hB : 0 ≤ B)
    (hf : Martingale f F μ) (hLp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ)
    (hzero : ∀ ω, f 0 ω = 0) (N : ℕ)
    (hbound : ∀ j < N, (∫ ω, |increment f j ω| ^ p ∂μ) ≤ B) :
    (∫ ω, |f N ω| ^ p ∂μ) ≤
      (2 * taylorConstant p * ((1+2*taylorConstant p) ^ (p-2)+1)) * B * ((N : ℝ)+1) ^ (p/2) := by
  let A := 1+2*taylorConstant p
  let D := (N : ℝ)+1
  let R := A*Real.sqrt D
  have hC := taylor_constant_pos p hp
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hR : 0 < R := mul_pos hA (Real.sqrt_pos.mpr hD0)
  have hs : R ^ 2 = A ^ 2 * D := by dsimp [R]; rw [mul_pow, Real.sq_sqrt hD0.le]
  have hscale : 2*taylorConstant p * ((N : ℝ)+1) ≤ R ^ 2 := by
    rw [hs]
    have ha : 2*taylorConstant p ≤ A^2 := by dsimp [A]; nlinarith [sq_nonneg (taylorConstant p)]
    exact mul_le_mul_of_nonneg_right ha hD0.le
  have hfini := finite_martingale_scaled_bound μ F f p R B hp hR hB hf hLp hzero N hscale hbound
  have hpure := square_root_clock_power p A D hp hA hD
  have hh := mul_le_mul_of_nonneg_left hpure (mul_nonneg (by positivity : 0 ≤ 2*taylorConstant p) hB)
  dsimp only [R, D, A] at hfini hh
  nlinarith

theorem conditional_martingale_power_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (D : ℕ → Ω → ℝ)
    (p C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (hD : ∀ n, Measurable[F (n+1)] (D n))
    (hmean : ∀ n, μ[D n | F n] =ᵐ[μ] fun _ => 0)
    (hmom : ∀ n, positiveConditionalMoment (F 0) μ
      (fun ω => ENNReal.ofReal (|D n ω| ^ p)) ≤ᵐ[μ] fun _ => ENNReal.ofReal C) (N : ℕ) :
    positiveConditionalMoment (F 0) μ
      (fun ω => ENNReal.ofReal (|differenceSum D N ω| ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal ((2 * taylorConstant p * ((1+2*taylorConstant p) ^ (p-2)+1)) *
        C * ((N : ℝ)+1) ^ (p/2)) := by
  let K := 2 * taylorConstant p * ((1+2*taylorConstant p) ^ (p-2)+1)
  have hK : 0 ≤ K := by have hpos := taylor_constant_pos p hp; dsimp [K]; positivity
  have hDLp (n : ℕ) : MemLp (D n) (ENNReal.ofReal p) μ :=
    memLp_of_positive_power_bound (F 0) μ (F.le 0) (D n) ((hD n).mono (F.le (n+1)) le_rfl)
      p C (by linarith) (hmom n)
  let f := differenceSum D
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ p))
  have hf : Martingale f F μ := difference_martingale F D (fun n => (hD n).stronglyMeasurable)
    (fun n => (hDLp n).integrable hp1) hmean
  have hzero (ω : Ω) : f 0 ω = 0 := by simp [f, differenceSum]
  have hinc (j : ℕ) : increment f j = D j := by
    funext ω
    exact difference_sum_increment D j ω
  have hLp (n : ℕ) : MemLp (f n) (ENNReal.ofReal p) μ := by
    apply process_memLp_of_increments hzero
    intro j
    rw [hinc]
    exact hDLp j
  have hDi (j : ℕ) : Integrable (fun ω => |D j ω| ^ p) μ :=
    Paper002.Moment.absolute_power_integrable (by linarith) (hDLp j)
  have hCE (j : ℕ) : μ[(fun ω => |D j ω| ^ p) | F 0] ≤ᵐ[μ] fun _ => C :=
    positive_moment_real_bound (F 0) (F.le 0) _ _
      ((continuous_abs.measurable.comp ((hD j).mono (F.le (j+1)) le_rfl)).pow_const p)
      (fun ω => Real.rpow_nonneg (abs_nonneg _) _) (hDi j) (fun _ => hC) (hmom j)
  apply positive_moment_le_of_integrals (F 0) μ (F.le 0) _ _
    ((continuous_abs.measurable.comp (((hf.stronglyMeasurable N).measurable).mono (F.le N) le_rfl)).pow_const p).ennreal_ofReal
    measurable_const
  intro S hS
  have hSg : MeasurableSet S := F.le 0 _ hS
  have hb (j : ℕ) : (∫ ω in S, |D j ω| ^ p ∂μ) ≤ C * μ.real S := by
    have hh := integral_mono_ae (μ := μ.restrict S) integrable_condExp.integrableOn
      (integrable_const C) (ae_restrict_of_ae (hCE j))
    rw [setIntegral_condExp (F.le 0) (hDi j) hS] at hh
    simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm] using hh
  have hs := finite_martingale_power_moment (μ.restrict S) F f p (C * μ.real S) hp
    (mul_nonneg hC (measureReal_nonneg)) (martingale_restrict_initial hf S hS)
    (fun n => (hLp n).restrict S) hzero N (fun j _ => by
      simpa only [hinc] using hb j)
  have hfi := Paper002.Moment.absolute_power_integrable (by linarith) (hLp N)
  calc
    _ = ENNReal.ofReal (∫ ω in S, |f N ω| ^ p ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hfi.integrableOn
        (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg _) _)).symm
    _ ≤ ENNReal.ofReal (K*C*((N : ℝ)+1)^(p/2) * μ.real S) := ENNReal.ofReal_le_ofReal (by
      dsimp only [K] at hs ⊢
      nlinarith)
    _ = ENNReal.ofReal (K*C*((N : ℝ)+1)^(p/2)) * μ S := by
      rw [ENNReal.ofReal_mul (by positivity), Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

end GramCov.AuxiliaryScore
