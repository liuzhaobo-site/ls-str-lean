import LegacyPaper002.Whitening
import LegacyPaper002.ProjectedMoment
import LegacyPaper002.RestartMoment

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace Paper002.Moment

noncomputable def informationPrefix {d : ℕ} (A₀ : Mat d) (H : ℕ → Mat d) (n : ℕ) : Mat d :=
  A₀ + ∑ j ∈ Finset.range n, H j

theorem information_prefix_quadratic {d : ℕ} (A₀ : Mat d) (H : ℕ → Mat d) (n : ℕ) (x : Vec d) :
    x ⬝ᵥ (informationPrefix A₀ H n *ᵥ x) =
      x ⬝ᵥ (A₀ *ᵥ x) + ∑ j ∈ Finset.range n, x ⬝ᵥ (H j *ᵥ x) := by
  rw [informationPrefix, add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]

theorem information_prefix_positive {d : ℕ} (A₀ : Mat d) (h₀ : A₀.PosDef)
    (H : ℕ → Mat d) (hH : ∀ j, (H j).PosSemidef) (n : ℕ) :
    (informationPrefix A₀ H n).PosDef := by
  have hs : (∑ j ∈ Finset.range n, H j).PosSemidef := by
    simpa only [one_smul] using weighted_matrix_positive (Finset.range n) (fun _ => (1 : ℝ)) H
      (fun _ _ => zero_le_one) (fun j _ => hH j)
  exact h₀.add_posSemidef hs

theorem information_prefix_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (A₀ : Ω → Mat d) (H : ℕ → Ω → Mat d) (h₀ : Measurable A₀)
    (hH : ∀ j, Measurable (H j)) (n : ℕ) :
    Measurable (fun ω => informationPrefix (A₀ ω) (fun j => H j ω) n) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  simp only [informationPrefix, Matrix.add_apply, Matrix.sum_apply]
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp h₀)).add
    (Finset.measurable_sum _ (fun k _ => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hH k))))

theorem projection_comparison_budget {d : ℕ} (A₀ : Mat d) (h₀ : A₀.PosSemidef)
    (H D : ℕ → Mat d) (K : ℝ) (hK : 0 ≤ K)
    (hdom : ∀ j x, x ⬝ᵥ (D j *ᵥ x) ≤ K * (x ⬝ᵥ (H j *ᵥ x))) (n : ℕ) (x : Vec d) :
    (∑ j ∈ Finset.range n, x ⬝ᵥ (D j *ᵥ x)) ≤ K * (x ⬝ᵥ (informationPrefix A₀ H n *ᵥ x)) := by
  rw [information_prefix_quadratic]
  have hp : 0 ≤ x ⬝ᵥ (A₀ *ᵥ x) := by simpa only [star_trivial] using h₀.2 x
  calc
    _ ≤ ∑ j ∈ Finset.range n, K * (x ⬝ᵥ (H j *ᵥ x)) := Finset.sum_le_sum (fun j _ => hdom j x)
    _ = K * ∑ j ∈ Finset.range n, x ⬝ᵥ (H j *ᵥ x) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp) hK

theorem whitened_projection_budget {d : ℕ} (A₀ : Mat d) (h₀ : A₀.PosDef)
    (H D : ℕ → Mat d) (hH : ∀ j, (H j).PosSemidef) (K : ℝ) (hK : 0 ≤ K)
    (hdom : ∀ j x, x ⬝ᵥ (D j *ᵥ x) ≤ K * (x ⬝ᵥ (H j *ᵥ x))) (n : ℕ) (i : Fin d) :
    (∑ j ∈ Finset.range n, (inverseSqrt (informationPrefix A₀ H n) i) ⬝ᵥ
      (D j *ᵥ (inverseSqrt (informationPrefix A₀ H n) i))) ≤ K := by
  have h := projection_comparison_budget A₀ h₀.posSemidef H D K hK hdom n
    (inverseSqrt (informationPrefix A₀ H n) i)
  simpa only [inverse_sqrt_rows _ (information_prefix_positive A₀ h₀ H hH n), mul_one] using h

theorem inverse_energy_comparison {d : ℕ} (A E : Mat d) (hA : A.PosDef) (hE : E.PosDef)
    (c : ℝ) (hc : 0 < c)
    (hlower : ∀ x : Vec d, c * (x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ (E *ᵥ x)) (N : Vec d) :
    N ⬝ᵥ (E⁻¹ *ᵥ N) ≤ c⁻¹ * (N ⬝ᵥ (A⁻¹ *ᵥ N)) := by
  let x := N ⬝ᵥ (E⁻¹ *ᵥ N)
  let y := N ⬝ᵥ (A⁻¹ *ᵥ N)
  have hx : 0 ≤ x := by simpa only [star_trivial] using hE.inv.posSemidef.2 N
  have hy : 0 ≤ y := by simpa only [star_trivial] using hA.inv.posSemidef.2 N
  have hl := hlower (E⁻¹ *ᵥ N)
  rw [inverse_action E N hE, dotProduct_comm (E⁻¹ *ᵥ N) N] at hl
  have hq := inverse_weighted_pairing A N (E⁻¹ *ᵥ N) y hA le_rfl
  by_cases hzero : x = 0
  · change x ≤ c⁻¹ * y
    rw [hzero]
    exact mul_nonneg (inv_nonneg.mpr hc.le) hy
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hzero)
    have h1 := mul_le_mul_of_nonneg_left hq hc.le
    have h2 := mul_le_mul_of_nonneg_left hl hy
    have hprod : (c * x) * x ≤ y * x := by nlinarith only [h1,h2]
    have hcancel : c * x ≤ y := (mul_le_mul_right hxp).mp hprod
    change x ≤ c⁻¹ * y
    calc
      x ≤ y / c := (le_div_iff₀ hc).mpr (by nlinarith only [hcancel])
      _ = c⁻¹ * y := by ring

theorem fixed_time_energy_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (A₀ : Ω → Mat d) (h₀m : Measurable[F 0] A₀) (h₀ : ∀ ω, (A₀ ω).PosDef)
    (H D : ℕ → Ω → Mat d) (hHm : ∀ n, Measurable[F 0] (H n))
    (hH : ∀ n ω, (H n ω).PosSemidef) (hDm : ∀ n, Measurable[F n] (D n))
    (hD : ∀ n ω, (D n ω).PosSemidef)
    (K c p C₂ Cₛ : ℝ) (hK : 0 ≤ K) (hc : 0 < c) (hp : 2 < p)
    (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hdom : ∀ n ω x, x ⬝ᵥ (D n ω *ᵥ x) ≤ K * (x ⬝ᵥ (H n ω *ᵥ x)))
    (hlower : ∀ n ω x, c * (x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => H j ω) n *ᵥ x)) ≤
      x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => D j ω) n *ᵥ x))
    (N : ℕ → Ω → Vec d) (hN : Martingale N F μ) (hzero : ∀ ω, N 0 ω = 0)
    (hsecond : ∀ n (a : Ω → Vec d), Measurable[F n] a →
      positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal ((a ω ⬝ᵥ (N (n + 1) ω - N n ω)) ^ 2)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (C₂ * (a ω ⬝ᵥ (D n ω *ᵥ a ω))))
    (hhigh : ∀ n (a : Ω → Vec d), Measurable[F n] a →
      positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|a ω ⬝ᵥ (N (n + 1) ω - N n ω)| ^ p)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (Cₛ * (a ω ⬝ᵥ (D n ω *ᵥ a ω)) ^ (p / 2)))
    (τ : Ω → ℕ) (hτ : Measurable[F 0] τ) :
    positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal
      ((N (τ ω) ω ⬝ᵥ ((informationPrefix (A₀ ω) (fun j => D j ω) (τ ω))⁻¹ *ᵥ N (τ ω) ω)) ^ (p / 2))) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal ((c⁻¹) ^ (p / 2) * vectorConstant d p C₂ Cₛ * K ^ (p / 2)) := by
  let A : Ω → Mat d := fun ω => informationPrefix (A₀ ω) (fun j => H j ω) (τ ω)
  let E : Ω → Mat d := fun ω => informationPrefix (A₀ ω) (fun j => D j ω) (τ ω)
  let C : Ω → Mat d := fun ω => inverseSqrt (A ω)
  have hAm : Measurable[F 0] A := measurable_natural_selection (mΩ := F 0)
    (fun n ω => informationPrefix (A₀ ω) (fun j => H j ω) n)
    (information_prefix_measurable (mΩ := F 0) A₀ H h₀m hHm) τ hτ
  have hAP (ω : Ω) : (A ω).PosDef := information_prefix_positive (A₀ ω) (h₀ ω)
    (fun j => H j ω) (fun j => hH j ω) (τ ω)
  have hCm : Measurable[F 0] C := inverse_sqrt_measurable (mΩ := F 0) A hAm hAP
  have hrow (i : Fin d) : Measurable[F 0] (fun ω => C ω i) := (measurable_pi_apply i).comp hCm
  let b : Fin d → ℕ → Ω → ℝ := fun i n ω => C ω i ⬝ᵥ (D n ω *ᵥ C ω i)
  have hbm (i : Fin d) (n : ℕ) : Measurable[F n] (b i n) :=
    quadratic_measurable (mΩ := F n) (D n) (fun ω => C ω i) (hDm n)
      ((hrow i).mono (F.mono (Nat.zero_le n)) le_rfl)
  have hb0 (i : Fin d) (n : ℕ) (ω : Ω) : 0 ≤ b i n ω := by
    simpa only [star_trivial] using (hD n ω).2 (C ω i)
  have hbudget (i : Fin d) (ω : Ω) : (∑ n ∈ Finset.range (τ ω), b i n ω) ≤ K :=
    whitened_projection_budget (A₀ ω) (h₀ ω) (fun j => H j ω) (fun j => D j ω)
      (fun j => hH j ω) K hK (fun j x => hdom j ω x) (τ ω) i
  have hs (i : Fin d) (n : ℕ) := hsecond n (fun ω => C ω i)
    ((hrow i).mono (F.mono (Nat.zero_le n)) le_rfl)
  have hh (i : Fin d) (n : ℕ) := hhigh n (fun ω => C ω i)
    ((hrow i).mono (F.mono (Nat.zero_le n)) le_rfl)
  have hw := initial_matrix_fixed_moment hN hzero C hCm τ hτ (fun _ => K) measurable_const
    b hbm hb0 hbudget p C₂ Cₛ hp hC₂ hCₛ hs hh
  have hEP (ω : Ω) : (E ω).PosDef := information_prefix_positive (A₀ ω) (h₀ ω)
    (fun j => D j ω) (fun j => hD j ω) (τ ω)
  have hEm : Measurable E := measurable_natural_selection
    (fun n ω => informationPrefix (A₀ ω) (fun j => D j ω) n)
    (information_prefix_measurable A₀ D (h₀m.mono (F.le 0) le_rfl)
      (fun j => (hDm j).mono (F.le j) le_rfl)) τ (hτ.mono (F.le 0) le_rfl)
  have hNt : Measurable (fun ω => N (τ ω) ω) := measurable_natural_selection N
    (fun n => (hN.stronglyMeasurable n).measurable.mono (F.le n) le_rfl) τ (hτ.mono (F.le 0) le_rfl)
  let X : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal ((N (τ ω) ω ⬝ᵥ ((E ω)⁻¹ *ᵥ N (τ ω) ω)) ^ (p / 2))
  let Y : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (‖WithLp.toLp 2 (C ω *ᵥ N (τ ω) ω)‖ ^ p)
  let L := ENNReal.ofReal ((c⁻¹) ^ (p / 2))
  have hX : Measurable X := ((quadratic_measurable _ _
    ((measurable_matrix_inverse d).comp hEm) hNt).pow_const (p / 2)).ennreal_ofReal
  have hY : Measurable Y := ((euclidean_norm_measurable _ (measurable_matrix_mulVec d C _
    (hCm.mono (F.le 0) le_rfl) hNt)).pow_const p).ennreal_ofReal
  have hpoint : X ≤ᵐ[μ] fun ω => L * Y ω := ae_of_all μ fun ω => by
    have he := inverse_energy_comparison (A ω) (E ω) (hAP ω) (hEP ω) c hc (hlower (τ ω) ω) (N (τ ω) ω)
    rw [← inverse_sqrt_energy (A ω) (hAP ω) (N (τ ω) ω)] at he
    have h0 : 0 ≤ N (τ ω) ω ⬝ᵥ ((E ω)⁻¹ *ᵥ N (τ ω) ω) := by
      simpa only [star_trivial] using (hEP ω).inv.posSemidef.2 (N (τ ω) ω)
    have h := Real.rpow_le_rpow h0 he (by linarith : 0 ≤ p / 2)
    rw [Real.mul_rpow (inv_nonneg.mpr hc.le) (sq_nonneg _),
      ← Real.rpow_natCast_mul (norm_nonneg _) 2 (p / 2)] at h
    norm_num only [Nat.cast_ofNat] at h
    rw [show (2 : ℝ) * (p / 2) = p by ring] at h
    have h' := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hc.le) _)] at h'
    exact h'
  have hmon := positive_moment_mono (F 0) μ (F.le 0) X _ hX (measurable_const.mul hY) hpoint
  have hmul := positive_moment_pullout (F 0) μ (F.le 0) Y (fun _ => L) hY measurable_const
  filter_upwards [hmon,hmul,hw] with ω hmon hmul hw
  rw [hmul] at hmon
  have h := hmon.trans (mul_le_mul_left' hw L)
  have he : L * ENNReal.ofReal (vectorConstant d p C₂ Cₛ * K ^ (p / 2)) =
      ENNReal.ofReal ((c⁻¹) ^ (p / 2) * vectorConstant d p C₂ Cₛ * K ^ (p / 2)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hc.le) _)]
    congr 1; ring
  exact h.trans_eq he

theorem inverse_sqrt_power {d : ℕ} (A : Mat d) (hA : A.PosDef) (N : Vec d) (p : ℝ) :
    ‖WithLp.toLp 2 (inverseSqrt A *ᵥ N)‖ ^ p = (N ⬝ᵥ (A⁻¹ *ᵥ N)) ^ (p / 2) := by
  rw [← inverse_sqrt_energy A hA N, ← Real.rpow_natCast_mul (norm_nonneg _) 2 (p / 2)]
  congr 1
  norm_num
  <;> ring

theorem fixed_time_normalized_score {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (A₀ : Ω → Mat d) (h₀m : Measurable[F 0] A₀) (h₀ : ∀ ω, (A₀ ω).PosDef)
    (H D : ℕ → Ω → Mat d) (hHm : ∀ n, Measurable[F 0] (H n))
    (hH : ∀ n ω, (H n ω).PosSemidef) (hDm : ∀ n, Measurable[F n] (D n))
    (hD : ∀ n ω, (D n ω).PosSemidef)
    (K c p C₂ Cₛ : ℝ) (hK : 0 ≤ K) (hc : 0 < c) (hp : 2 < p)
    (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (hdom : ∀ n ω x, x ⬝ᵥ (D n ω *ᵥ x) ≤ K * (x ⬝ᵥ (H n ω *ᵥ x)))
    (hlower : ∀ n ω x, c * (x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => H j ω) n *ᵥ x)) ≤
      x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => D j ω) n *ᵥ x))
    (N : ℕ → Ω → Vec d) (hN : Martingale N F μ) (hzero : ∀ ω, N 0 ω = 0)
    (hsecond : ∀ n (a : Ω → Vec d), Measurable[F n] a →
      positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal ((a ω ⬝ᵥ (N (n + 1) ω - N n ω)) ^ 2)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (C₂ * (a ω ⬝ᵥ (D n ω *ᵥ a ω))))
    (hhigh : ∀ n (a : Ω → Vec d), Measurable[F n] a →
      positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|a ω ⬝ᵥ (N (n + 1) ω - N n ω)| ^ p)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (Cₛ * (a ω ⬝ᵥ (D n ω *ᵥ a ω)) ^ (p / 2)))
    (τ : Ω → ℕ) (hτ : Measurable[F 0] τ) :
    positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal
      (‖WithLp.toLp 2 (inverseSqrt (informationPrefix (A₀ ω) (fun j => D j ω) (τ ω)) *ᵥ N (τ ω) ω)‖ ^ p)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal ((c⁻¹) ^ (p / 2) * vectorConstant d p C₂ Cₛ * K ^ (p / 2)) := by
  have h := fixed_time_energy_moment F A₀ h₀m h₀ H D hHm hH hDm hD K c p C₂ Cₛ
    hK hc hp hC₂ hCₛ hdom hlower N hN hzero hsecond hhigh τ hτ
  have he (ω : Ω) : ‖WithLp.toLp 2
      (inverseSqrt (informationPrefix (A₀ ω) (fun j => D j ω) (τ ω)) *ᵥ N (τ ω) ω)‖ ^ p =
        (N (τ ω) ω ⬝ᵥ ((informationPrefix (A₀ ω) (fun j => D j ω) (τ ω))⁻¹ *ᵥ N (τ ω) ω)) ^ (p / 2) :=
    inverse_sqrt_power _ (information_prefix_positive (A₀ ω) (h₀ ω) (fun j => D j ω) (fun j => hD j ω) (τ ω)) _ p
  simpa only [he] using h

end Paper002.Moment
