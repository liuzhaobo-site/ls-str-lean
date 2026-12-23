import Paper.MartingaleMoment
import Paper.StableSpectrum
import Paper.NoiseRecursion
import Paper.CovarianceLower

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.AuxiliaryScore

theorem initial_product_power_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (c w : Ω → ℝ) (j : ℕ) (p K B : ℝ) (hK : 0 ≤ K)
    (hc : Measurable[F j] c) (hw : Measurable w)
    (hnoise : positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal (|w ω| ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal K)
    (hcoef : positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|c ω| ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal B) :
    positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (|c ω * w ω| ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal (K*B) := by
  let X := fun ω => ENNReal.ofReal (|c ω * w ω| ^ p)
  let Y := fun ω => ENNReal.ofReal (K*|c ω|^p)
  have hX : Measurable X := ((continuous_abs.measurable.comp ((hc.mono (F.le j) le_rfl).mul hw)).pow_const p).ennreal_ofReal
  have hY : Measurable Y := (measurable_const.mul ((continuous_abs.measurable.comp
    (hc.mono (F.le j) le_rfl)).pow_const p)).ennreal_ofReal
  have hf := GramCov.PredictableClock.predictable_product_power_bound (F j) μ (F.le j) c w hc hw p K hnoise
  have hmono := positive_moment_mono (F 0) μ (F.le 0) (positiveConditionalMoment (F j) μ X) Y
    ((positive_moment_measurable (F j) μ X).mono (F.le j) le_rfl) hY hf
  have ht := positive_moment_tower (F 0) (F j) μ (F.mono (Nat.zero_le j)) (F.le j) X hX
  have hid : Y = fun ω => ENNReal.ofReal K * ENNReal.ofReal (|c ω| ^ p) := by
    funext ω
    exact ENNReal.ofReal_mul hK
  rw [hid] at hmono
  have hpull := positive_moment_pullout (F 0) μ (F.le 0)
    (fun ω => ENNReal.ofReal (|c ω| ^ p)) (fun _ => ENNReal.ofReal K)
    ((continuous_abs.measurable.comp (hc.mono (F.le j) le_rfl)).pow_const p).ennreal_ofReal measurable_const
  filter_upwards [hmono, ht, hpull, hcoef] with ω hm ht hp hc
  change positiveConditionalMoment (F 0) μ X ω ≤ ENNReal.ofReal (K*B)
  calc
    _ = positiveConditionalMoment (F 0) μ (positiveConditionalMoment (F j) μ X) ω := ht.symm
    _ ≤ positiveConditionalMoment (F 0) μ
        (fun ω => ENNReal.ofReal K * ENNReal.ofReal (|c ω| ^ p)) ω := hm
    _ = ENNReal.ofReal K * positiveConditionalMoment (F 0) μ
        (fun ω => ENNReal.ofReal (|c ω| ^ p)) ω := hp
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal B := mul_le_mul_left' hc _
    _ = _ := (ENNReal.ofReal_mul hK).symm


theorem finite_weighted_power {ι : Type*} (s : Finset ι) (a x : ι → ℝ) (p : ℝ) (hp : 1 ≤ p) :
    |∑ i ∈ s, a i * x i| ^ p ≤ (∑ i ∈ s, |a i|) ^ (p-1) *
      (∑ i ∈ s, |a i| * |x i| ^ p) := by
  classical
  let A := ∑ i ∈ s, |a i|
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hab : |∑ i ∈ s, a i * x i| ≤ ∑ i ∈ s, |a i| * |x i| := by
    simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun i => a i * x i) s
  rcases eq_or_lt_of_le hA0 with hA | hA
  · have hai (i : ι) (hi : i ∈ s) : a i = 0 := by
      have hb := Finset.single_le_sum (fun j (_ : j ∈ s) => abs_nonneg (a j)) hi
      change |a i| ≤ A at hb
      rw [← hA] at hb
      exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
    have hz : (∑ i ∈ s, a i * x i) = 0 := Finset.sum_eq_zero fun i hi => by rw [hai i hi, zero_mul]
    rw [hz, abs_zero, Real.zero_rpow (by linarith : p ≠ 0)]
    exact mul_nonneg (Real.rpow_nonneg hA0 _) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
  · have hw : ∑ i ∈ s, |a i| / A = 1 := by rw [← Finset.sum_div]; exact div_self hA.ne'
    have hj := Real.rpow_arith_mean_le_arith_mean_rpow s (fun i => |a i|/A) (fun i => |x i|)
      (fun i _ => div_nonneg (abs_nonneg _) hA.le) hw (fun i _ => abs_nonneg _) hp
    have hleft : (∑ i ∈ s, |a i| / A * |x i|) = (∑ i ∈ s, |a i| * |x i|) / A := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hright : (∑ i ∈ s, |a i| / A * |x i| ^ p) = (∑ i ∈ s, |a i| * |x i| ^ p) / A := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hleft, hright, Real.div_rpow (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hA.le] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hA.le p)
    have hid : A ^ p * ((∑ i ∈ s, |a i| * |x i|) ^ p / A ^ p) =
        (∑ i ∈ s, |a i| * |x i|) ^ p := mul_div_cancel₀ _ (Real.rpow_pos_of_pos hA _).ne'
    have hpow : A ^ (p-1) = A ^ p / A := Real.rpow_sub_one hA.ne' p
    have hid2 : A ^ p * ((∑ i ∈ s, |a i| * |x i| ^ p) / A) =
        A ^ (p-1) * (∑ i ∈ s, |a i| * |x i| ^ p) := by rw [hpow]; ring
    rw [hid, hid2] at hmul
    exact (Real.rpow_le_rpow (abs_nonneg _) hab (by linarith)).trans hmul

theorem initial_finite_filter_power_bound {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (n : ℕ) (a w : Fin n → Ω → ℝ) (p A K : ℝ) (hp : 1 ≤ p) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (ha : ∀ i, Measurable[m] (a i)) (hw : ∀ i, Measurable (w i))
    (hweights : ∀ ω, ∑ i, |a i ω| ≤ A)
    (hnoise : ∀ i, positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|w i ω| ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal K) :
    positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|∑ i, a i ω * w i ω| ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal (K*A^p) := by
  classical
  let Z : Fin n → Ω → ℝ≥0∞ := fun i ω => ENNReal.ofReal (|a i ω|) * ENNReal.ofReal (|w i ω|^p)
  let U : Ω → ℝ := fun ω => ∑ i, |a i ω| * |w i ω|^p
  let Y : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (A^(p-1)*U ω)
  let X : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (|∑ i, a i ω*w i ω|^p)
  have hU0 (ω : Ω) : 0 ≤ U ω := Finset.sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hZi (i : Fin n) : Measurable (Z i) :=
    (continuous_abs.measurable.comp ((ha i).mono hm le_rfl)).ennreal_ofReal.mul
      ((continuous_abs.measurable.comp (hw i)).pow_const p).ennreal_ofReal
  have hUm : Measurable U := Finset.measurable_sum _ fun i _ =>
    (continuous_abs.measurable.comp ((ha i).mono hm le_rfl)).mul
      ((continuous_abs.measurable.comp (hw i)).pow_const p)
  have hY : Measurable Y := (measurable_const.mul hUm).ennreal_ofReal
  have hX : Measurable X := ((continuous_abs.measurable.comp
    (Finset.measurable_sum _ fun i _ => ((ha i).mono hm le_rfl).mul (hw i))).pow_const p).ennreal_ofReal
  have hdom : X ≤ᵐ[μ] Y := ae_of_all μ fun ω => ENNReal.ofReal_le_ofReal (by
    have ht := finite_weighted_power Finset.univ (fun i => a i ω) (fun i => w i ω) p hp
    have hpure := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => abs_nonneg _) (hweights ω) (by linarith : 0 ≤ p-1)) (hU0 ω)
    exact ht.trans hpure)
  have hmono := positive_moment_mono m μ hm X Y hX hY hdom
  have hsum := positive_moment_finset_sum Finset.univ m μ hm Z hZi
  have hYi : Y = fun ω => ENNReal.ofReal (A^(p-1)) * ∑ i, Z i ω := by
    funext ω
    rw [show Y ω = ENNReal.ofReal (A^(p-1)*U ω) from rfl,
      ENNReal.ofReal_mul (Real.rpow_nonneg hA _)]
    congr 1
    rw [show U ω = ∑ i, |a i ω| * |w i ω|^p from rfl, ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro i _
      exact ENNReal.ofReal_mul (abs_nonneg _)
    · intro i _
      exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [hYi] at hmono
  have hpull := positive_moment_pullout m μ hm (fun ω => ∑ i, Z i ω)
    (fun _ => ENNReal.ofReal (A^(p-1))) (Finset.measurable_sum _ fun i _ => hZi i) measurable_const
  have hcoef (i : Fin n) := positive_moment_pullout m μ hm
    (fun ω => ENNReal.ofReal (|w i ω|^p)) (fun ω => ENNReal.ofReal (|a i ω|))
    ((continuous_abs.measurable.comp (hw i)).pow_const p).ennreal_ofReal
    (continuous_abs.measurable.comp (ha i)).ennreal_ofReal
  have hall := ae_all_iff.mpr fun i => (hcoef i).and (hnoise i)
  filter_upwards [hmono, hsum, hpull, hall] with ω hm hsum hpull hall
  have hZ (i : Fin n) : positiveConditionalMoment m μ (Z i) ω ≤
      ENNReal.ofReal (K*|a i ω|) := by
    have he := (hall i).1
    change positiveConditionalMoment m μ (Z i) ω = _ at he
    rw [he]
    apply (mul_le_mul_left' (hall i).2 _).trans_eq
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
  have hzsum : (∑ i, positiveConditionalMoment m μ (Z i) ω) ≤
      ENNReal.ofReal (K*A) := by
    calc
      _ ≤ ∑ i, ENNReal.ofReal (K*|a i ω|) := Finset.sum_le_sum fun i _ => hZ i
      _ = ENNReal.ofReal (K * ∑ i, |a i ω|) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
        intro i _
        exact mul_nonneg hK (abs_nonneg _)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hweights ω) hK)
  calc
    positiveConditionalMoment m μ X ω ≤ _ := hm
    _ = ENNReal.ofReal (A^(p-1)) * ∑ i, positiveConditionalMoment m μ (Z i) ω := by rw [hpull, hsum]
    _ ≤ ENNReal.ofReal (A^(p-1)) * ENNReal.ofReal (K*A) := mul_le_mul_left' hzsum _
    _ = ENNReal.ofReal (K*A^p) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hA _)]
      congr 1
      have he : A^(p-1)*A = A^p := by
        calc
          _ = A^(p-1)*A^(1 : ℝ) := by rw [Real.rpow_one]
          _ = A^(p-1+1) := (Real.rpow_add' hA (by linarith : p-1+1 ≠ 0)).symm
          _ = A^p := by congr 1; ring
      calc
        _ = K*(A^(p-1)*A) := by ring
        _ = _ := by rw [he]

theorem reversed_impulse_absolute_sum (g : ℕ → ℝ) (hg : Summable (fun j => |g j|)) (n : ℕ) :
    (∑ j ∈ Finset.range n, |g (n-(j+1))|) ≤ ∑' j, |g j| := by
  classical
  have hinj : Set.InjOn (fun j : ℕ => n-(j+1)) (Finset.range n) := by
    intro i hi j hj h
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    dsimp at h
    omega
  rw [← Finset.sum_image (f := fun j => |g j|) (g := fun j => n-(j+1)) hinj]
  exact hg.sum_le_tsum _ (fun j _ => abs_nonneg _)

theorem unit_projection_coefficient_budget {b : ℕ} (F : GramCov.RLS.Mat b)
    (c x : GramCov.RLS.Vec b) (hx : ∀ r, |x r| ≤ 1)
    (hs : ∀ r, Summable (fun j => |((F^j) *ᵥ c) r|)) (n : ℕ) :
    (∑ j ∈ Finset.range n, |x ⬝ᵥ ((F^(n-(j+1))) *ᵥ c)|) ≤
      ∑ r, ∑' j, |((F^j) *ᵥ c) r| := by
  classical
  calc
    _ ≤ ∑ j ∈ Finset.range n, ∑ r, |((F^(n-(j+1))) *ᵥ c) r| := by
      apply Finset.sum_le_sum
      intro j _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hx r) (abs_nonneg _)).trans_eq (one_mul _)
    _ = ∑ r, ∑ j ∈ Finset.range n, |((F^(n-(j+1))) *ᵥ c) r| := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun r _ => reversed_impulse_absolute_sum (fun j => ((F^j)*ᵥ c) r) (hs r) n

theorem stable_projection_power_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hs : ∀ r, Summable (fun j => |((F^j) *ᵥ c) r|))
    (a : Ω → GramCov.RLS.Vec b) (ha : Measurable[fil 0] a) (hac : ∀ ω r, |a ω r| ≤ 1)
    (w : ℕ → Ω → ℝ) (hw : ∀ j, Measurable[fil (j+1)] (w j))
    (p K : ℝ) (hp : 1 ≤ p) (hK : 0 ≤ K)
    (hhigh : ∀ j, positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (|w j ω| ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal K) (n : ℕ) :
    positiveConditionalMoment (fil 0) μ
      (fun ω => ENNReal.ofReal (|a ω ⬝ᵥ linearNoiseRun F c w n ω| ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal (K * (∑ r, ∑' j, |((F^j) *ᵥ c) r|)^p) := by
  let B := ∑ r, ∑' j, |((F^j) *ᵥ c) r|
  have hB : 0 ≤ B := Finset.sum_nonneg fun r _ => tsum_nonneg fun _ => abs_nonneg _
  let coeff : Fin n → Ω → ℝ := fun i ω => a ω ⬝ᵥ ((F^(n-(i.val+1))) *ᵥ c)
  have hcoef (i : Fin n) : Measurable[fil 0] (coeff i) :=
    @GramCov.measurable_dot_product Ω (fil 0) b _ _ ha measurable_const
  have hsum (ω : Ω) : ∑ i, |coeff i ω| ≤ B := by
    dsimp only [coeff]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => |a ω ⬝ᵥ ((F^(n-(j+1))) *ᵥ c)|) n]
    exact unit_projection_coefficient_budget F c (a ω) (hac ω) hs n
  have hmom (i : Fin n) : positiveConditionalMoment (fil 0) μ
      (fun ω => ENNReal.ofReal (|w i.val ω| ^ p)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K :=
    positive_moment_bound_tower (fil 0) (fil i.val) μ (fil.mono (Nat.zero_le _)) (fil.le _)
      _ (((continuous_abs.measurable.comp ((hw i.val).mono (fil.le (i.val+1)) le_rfl)).pow_const p).ennreal_ofReal)
      (ENNReal.ofReal K) (hhigh i.val)
  have hpure := initial_finite_filter_power_bound (fil 0) μ (fil.le 0) n coeff (fun i => w i.val)
    p B K hp hB hK hcoef (fun i => (hw i.val).mono (fil.le (i.val+1)) le_rfl) hsum hmom
  have hid : (fun ω => ∑ i, coeff i ω * w i.val ω) = fun ω => a ω ⬝ᵥ linearNoiseRun F c w n ω := by
    funext ω
    dsimp only [coeff]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (a ω ⬝ᵥ ((F^(n-(j+1))) *ᵥ c))*w j ω) n]
    exact (GramCov.AuxiliaryCovariance.linear_noise_projection F c (a ω) w n ω).symm
  have hpoint (ω : Ω) := congrFun hid ω
  change positiveConditionalMoment (fil 0) μ
    (fun ω => ENNReal.ofReal (|∑ i, coeff i ω*w i.val ω|^p)) ≤ᵐ[μ]
      (fun _ => ENNReal.ofReal (K*B^p)) at hpure
  simp_rw [hpoint] at hpure
  exact hpure


theorem initial_projection_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (fil : Filtration ℕ mΩ) {b : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (a : Ω → GramCov.RLS.Vec b) (ha : Measurable[fil 0] a)
    (w : ℕ → Ω → ℝ) (hw : ∀ j, Measurable[fil (j+1)] (w j)) (n : ℕ) :
    Measurable[fil n] (fun ω => a ω ⬝ᵥ linearNoiseRun F c w n ω) := by
  have hid : (fun ω => a ω ⬝ᵥ linearNoiseRun F c w n ω) =
      fun ω => ∑ i ∈ Finset.range n, (a ω ⬝ᵥ ((F^(n-(i+1))) *ᵥ c))*w i ω := by
    funext ω
    exact GramCov.AuxiliaryCovariance.linear_noise_projection F c (a ω) w n ω
  rw [hid]
  apply Finset.measurable_sum
  intro i hi
  exact (@GramCov.measurable_dot_product Ω (fil n) b _ _
    (ha.mono (fil.mono (Nat.zero_le n)) le_rfl) measurable_const).mul
      ((hw i).mono (fil.mono (by have := Finset.mem_range.mp hi; omega)) le_rfl)

theorem stable_noise_score_unit_power_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hs : ∀ r, Summable (fun j => |((F^j) *ᵥ c) r|))
    (a : Ω → GramCov.RLS.Vec b) (ha : Measurable[fil 0] a) (hac : ∀ ω r, |a ω r| ≤ 1)
    (w : ℕ → Ω → ℝ) (hw : ∀ j, Measurable[fil (j+1)] (w j))
    (hmean : ∀ j, μ[w j | fil j] =ᵐ[μ] fun _ => 0)
    (p K : ℝ) (hp : 2 < p) (hK : 0 ≤ K)
    (hhigh : ∀ j, positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (|w j ω| ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal K) (N : ℕ) :
    positiveConditionalMoment (fil 0) μ
      (fun ω => ENNReal.ofReal (|∑ j ∈ Finset.range N,
        (a ω ⬝ᵥ linearNoiseRun F c w j ω)*w j ω| ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal ((2 * taylorConstant p * ((1+2*taylorConstant p) ^ (p-2)+1)) *
        (K*K*(∑ r, ∑' j, |((F^j) *ᵥ c) r|)^p) * ((N : ℝ)+1) ^ (p/2)) := by
  let B := ∑ r, ∑' j, |((F^j) *ᵥ c) r|
  let q : ℕ → Ω → ℝ := fun j ω => a ω ⬝ᵥ linearNoiseRun F c w j ω
  let D : ℕ → Ω → ℝ := fun j ω => q j ω*w j ω
  have hq (j : ℕ) : Measurable[fil j] (q j) := initial_projection_predictable fil F c a ha w hw j
  have hD (j : ℕ) : Measurable[fil (j+1)] (D j) :=
    ((hq j).mono (fil.mono (Nat.le_succ j)) le_rfl).mul (hw j)
  have hpure (j : ℕ) : positiveConditionalMoment (fil 0) μ
      (fun ω => ENNReal.ofReal (|D j ω|^p)) ≤ᵐ[μ] fun _ => ENNReal.ofReal (K*K*B^p) := by
    have hh := initial_product_power_bound μ fil (q j) (w j) j p K (K*B^p) hK
      (hq j) ((hw j).mono (fil.le (j+1)) le_rfl) (hhigh j)
      (stable_projection_power_moment μ fil F c hs a ha hac w hw p K (by linarith) hK hhigh j)
    simpa only [mul_assoc] using hh
  have hDLp (j : ℕ) : MemLp (D j) (ENNReal.ofReal p) μ :=
    memLp_of_positive_power_bound (fil 0) μ (fil.le 0) (D j)
      ((hD j).mono (fil.le (j+1)) le_rfl) p (K*K*B^p) (by linarith) (hpure j)
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ p)
  have hwI (j : ℕ) : Integrable (w j) μ := by
    have ht := positive_moment_bound_tower (fil 0) (fil j) μ (fil.mono (Nat.zero_le _)) (fil.le _)
      _ (((continuous_abs.measurable.comp ((hw j).mono (fil.le (j+1)) le_rfl)).pow_const p).ennreal_ofReal)
      (ENNReal.ofReal K) (hhigh j)
    exact (memLp_of_positive_power_bound (fil 0) μ (fil.le 0) (w j)
      ((hw j).mono (fil.le (j+1)) le_rfl) p K (by linarith) ht).integrable hp1
  have hm (j : ℕ) : μ[D j | fil j] =ᵐ[μ] fun _ => 0 := by
    have he := condExp_mul_of_stronglyMeasurable_left (hq j).stronglyMeasurable
      ((hDLp j).integrable hp1) (hwI j)
    filter_upwards [he,hmean j] with ω he hz
    simpa only [Pi.mul_apply,hz,mul_zero] using he
  simpa only [differenceSum, D, q, B] using conditional_martingale_power_moment μ fil D
    p (K*K*B^p) hp (by positivity) hD hm hpure N


theorem initial_scale_power_bound {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (r X : Ω → ℝ) (hr : Measurable[m] r) (hr0 : ∀ ω, 0 ≤ r ω) (hX : Measurable X)
    (p C : ℝ) (hbound : positiveConditionalMoment m μ
      (fun ω => ENNReal.ofReal (|X ω|^p)) ≤ᵐ[μ] fun _ => ENNReal.ofReal C) :
    positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|r ω*X ω|^p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (C*r ω^p) := by
  have hid : (fun ω => ENNReal.ofReal (|r ω*X ω|^p)) =
      fun ω => ENNReal.ofReal (r ω^p)*ENNReal.ofReal (|X ω|^p) := by
    funext ω
    rw [abs_mul,abs_of_nonneg (hr0 ω),Real.mul_rpow (hr0 ω) (abs_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg (hr0 ω) _)]
  rw [hid]
  have h := positive_moment_pullout m μ hm (fun ω => ENNReal.ofReal (|X ω|^p))
    (fun ω => ENNReal.ofReal (r ω^p))
    ((continuous_abs.measurable.comp hX).pow_const p).ennreal_ofReal (hr.pow_const p).ennreal_ofReal
  filter_upwards [h,hbound] with ω he hb
  rw [he]
  apply (mul_le_mul_left' hb _).trans_eq
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hr0 ω) _),mul_comm]

theorem unit_projection_normalization {b : ℕ} (a : GramCov.RLS.Vec b) :
    (∀ r, |(‖WithLp.toLp 2 a‖)⁻¹*a r| ≤ 1) ∧
      (∀ r, ‖WithLp.toLp 2 a‖*((‖WithLp.toLp 2 a‖)⁻¹*a r)=a r) := by
  let R := ‖WithLp.toLp 2 a‖
  have hr : 0 ≤ R := norm_nonneg _
  have hc (i : Fin b) : |a i| ≤ R := euclidean_coordinate_abs_le a i
  by_cases hz : R=0
  · have ha (i : Fin b) : a i=0 := abs_eq_zero.mp (le_antisymm (by simpa only [hz] using hc i) (abs_nonneg _))
    constructor <;> intro i <;> simp [R,hz,ha i]
  · have hp : 0<R := lt_of_le_of_ne hr (Ne.symm hz)
    constructor
    · intro i
      rw [abs_mul,abs_of_pos (inv_pos.mpr hp)]
      exact (mul_le_mul_of_nonneg_left (hc i) (inv_nonneg.mpr hr)).trans_eq (inv_mul_cancel₀ hz)
    · intro i
      change R*(R⁻¹*a i)=a i
      rw [←mul_assoc,mul_inv_cancel₀ hz,one_mul]

theorem stable_noise_score_power_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b : ℕ} (F : GramCov.RLS.Mat b) (c : GramCov.RLS.Vec b)
    (hs : ∀ r, Summable (fun j => |((F^j) *ᵥ c) r|))
    (a : Ω → GramCov.RLS.Vec b) (ha : Measurable[fil 0] a)
    (w : ℕ → Ω → ℝ) (hw : ∀ j, Measurable[fil (j+1)] (w j))
    (hmean : ∀ j, μ[w j | fil j] =ᵐ[μ] fun _ => 0)
    (p K : ℝ) (hp : 2 < p) (hK : 0 ≤ K)
    (hhigh : ∀ j, positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (|w j ω| ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal K) (N : ℕ) :
    positiveConditionalMoment (fil 0) μ
      (fun ω => ENNReal.ofReal (|∑ j ∈ Finset.range N,
        (a ω ⬝ᵥ linearNoiseRun F c w j ω)*w j ω| ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (((2*taylorConstant p*((1+2*taylorConstant p)^(p-2)+1))*
        (K*K*(∑ r, ∑' j, |((F^j) *ᵥ c) r|)^p)*((N : ℝ)+1)^(p/2))*‖WithLp.toLp 2 (a ω)‖^p) := by
  let R := fun ω => ‖WithLp.toLp 2 (a ω)‖
  let u : Ω → GramCov.RLS.Vec b := fun ω i => (R ω)⁻¹*a ω i
  have hR : Measurable[fil 0] R := @euclidean_norm_measurable Ω (fil 0) b a ha
  have hu : Measurable[fil 0] u := by
    letI : MeasurableSpace Ω := fil 0
    exact measurable_pi_lambda _ fun i => hR.inv.mul ((measurable_pi_apply i).comp ha)
  have huc (ω : Ω) (i : Fin b) : |u ω i| ≤ 1 := (unit_projection_normalization (a ω)).1 i
  have hpure := stable_noise_score_unit_power_moment μ fil F c hs u hu huc w hw hmean p K hp hK hhigh N
  let X := fun ω => ∑ j ∈ Finset.range N, (u ω ⬝ᵥ linearNoiseRun F c w j ω)*w j ω
  have hX : Measurable X := Finset.measurable_sum _ fun j _ =>
    ((initial_projection_predictable fil F c u hu w hw j).mono (fil.le j) le_rfl).mul
      ((hw j).mono (fil.le (j+1)) le_rfl)
  have hscaled := initial_scale_power_bound (fil 0) μ (fil.le 0) R X hR (fun _ => norm_nonneg _)
    hX p _ hpure
  have hid (ω : Ω) : R ω*X ω = ∑ j ∈ Finset.range N,
      (a ω ⬝ᵥ linearNoiseRun F c w j ω)*w j ω := by
    dsimp only [X]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hv : R ω • u ω = a ω := by
      funext i
      exact (unit_projection_normalization (a ω)).2 i
    calc
      _ = ((R ω • u ω) ⬝ᵥ linearNoiseRun F c w j ω)*w j ω := by
        simp only [smul_dotProduct,smul_eq_mul,mul_assoc]
      _ = _ := by rw [hv]
  simp_rw [hid] at hscaled
  exact hscaled

end GramCov.AuxiliaryScore
