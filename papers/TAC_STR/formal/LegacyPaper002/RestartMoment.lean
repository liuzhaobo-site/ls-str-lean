import LegacyPaper002.MomentMax
import LegacyPaper002.MatrixBounds

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
namespace Paper002.Moment
variable {Ω : Type*}

theorem positive_moment_tower (m n : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hmn : m ≤ n) (hn : n ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable X) :
    positiveConditionalMoment m μ (positiveConditionalMoment n μ X) =ᵐ[μ]
      positiveConditionalMoment m μ X := by
  apply positive_moment_unique m μ (hmn.trans hn) _ _
    ((positive_moment_measurable n μ X).mono hn le_rfl) (positive_moment_measurable m μ X)
  intro S hS
  rw [positive_moment_set_integral m μ (hmn.trans hn) X hX S hS,
    positive_moment_set_integral n μ hn X hX S (hmn _ hS)]

theorem positive_moment_add (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X Y : Ω → ℝ≥0∞) (hX : Measurable X) (hY : Measurable Y) :
    positiveConditionalMoment m μ (fun ω => X ω + Y ω) =ᵐ[μ]
      fun ω => positiveConditionalMoment m μ X ω + positiveConditionalMoment m μ Y ω := by
  apply positive_moment_unique m μ hm _ _ (hX.add hY)
    ((positive_moment_measurable m μ X).add (positive_moment_measurable m μ Y))
  intro S hS
  rw [lintegral_add_left ((positive_moment_measurable m μ X).mono hm le_rfl),
    lintegral_add_left hX, positive_moment_set_integral m μ hm X hX S hS,
    positive_moment_set_integral m μ hm Y hY S hS]

theorem positive_moment_bound_tower (m n : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hmn : m ≤ n) (hn : n ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable X) (K : ℝ≥0∞)
    (hbound : positiveConditionalMoment n μ X ≤ᵐ[μ] fun _ => K) :
    positiveConditionalMoment m μ X ≤ᵐ[μ] fun _ => K := by
  have ht := positive_moment_tower m n μ hmn hn X hX
  have h := positive_moment_mono m μ (hmn.trans hn) _ _
    ((positive_moment_measurable n μ X).mono hn le_rfl) measurable_const hbound
  have hc := positive_moment_const m μ (hmn.trans hn) K
  filter_upwards [ht, h, hc] with ω ht hb hc
  exact ht.symm.le.trans (hb.trans hc.le)

theorem conditional_restart_bound (m n : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hmn : m ≤ n) (hn : n ≤ mΩ)
    (Z X Y W : Ω → ℝ≥0∞) (hZ : Measurable Z) (hX : Measurable X) (hY : Measurable Y)
    (hW : Measurable[m] W) (KX KY : ℝ≥0∞)
    (hdom : Z ≤ᵐ[μ] fun ω => W ω * (X ω + Y ω))
    (hfuture : positiveConditionalMoment n μ X ≤ᵐ[μ] fun _ => KX)
    (hpast : positiveConditionalMoment m μ Y ≤ᵐ[μ] fun _ => KY) :
    positiveConditionalMoment m μ Z ≤ᵐ[μ] fun ω => W ω * (KX + KY) := by
  have hm := hmn.trans hn
  have hxf := positive_moment_bound_tower m n μ hmn hn X hX KX hfuture
  have hmon := positive_moment_mono m μ hm Z _ hZ ((hW.mono hm le_rfl).mul (hX.add hY)) hdom
  have hmul := positive_moment_pullout m μ hm (fun ω => X ω + Y ω) W (hX.add hY) hW
  have hadd := positive_moment_add m μ hm X Y hX hY
  filter_upwards [hxf, hpast, hmon, hmul, hadd] with ω hx hy hz hmul hadd
  rw [hmul, hadd] at hz
  exact hz.trans (mul_le_mul_left' (add_le_add hx hy) _)

theorem restarted_pairing_power {d : ℕ} (E₀ E : Mat d) (a N₀ N : Vec d) (D s : ℝ)
    (h₀ : E₀.PosDef) (hE : E.PosDef) (hD : 0 ≤ D) (hs : 0 ≤ s)
    (ha : a ⬝ᵥ (E₀⁻¹ *ᵥ a) ≤ D)
    (hle : ∀ v : Vec d, v ⬝ᵥ (E₀ *ᵥ v) ≤ v ⬝ᵥ (E *ᵥ v)) :
    |a ⬝ᵥ (E⁻¹ *ᵥ N)| ^ s ≤ 2 ^ s * D ^ (s / 2) *
      (((E⁻¹ *ᵥ (N - N₀)) ⬝ᵥ (E₀ *ᵥ (E⁻¹ *ᵥ (N - N₀)))) ^ (s / 2) +
        (N₀ ⬝ᵥ (E₀⁻¹ *ᵥ N₀)) ^ (s / 2)) := by
  have hF := inverse_pairing_moment_bound E₀ a (E⁻¹ *ᵥ (N - N₀)) D s h₀ hD hs ha
  have hP := inverse_pairing_moment_bound E₀ a (E⁻¹ *ᵥ N₀) D s h₀ hD hs ha
  have hC := inverse_past_energy_contraction E₀ E N₀ h₀ hE hle
  have hC0 : 0 ≤ (E⁻¹ *ᵥ N₀) ⬝ᵥ (E₀ *ᵥ (E⁻¹ *ᵥ N₀)) := by
    simpa only [star_trivial] using h₀.posSemidef.2 (E⁻¹ *ᵥ N₀)
  have hP' := hP.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hC0 hC (div_nonneg hs (by norm_num))) (Real.rpow_nonneg hD _))
  have he : a ⬝ᵥ (E⁻¹ *ᵥ N) = a ⬝ᵥ (E⁻¹ *ᵥ (N - N₀)) + a ⬝ᵥ (E⁻¹ *ᵥ N₀) := by
    rw [mulVec_sub, dotProduct_sub]
    ring
  have hA := abs_add_le (a ⬝ᵥ (E⁻¹ *ᵥ (N - N₀))) (a ⬝ᵥ (E⁻¹ *ᵥ N₀))
  rw [← he] at hA
  have hS := (Real.rpow_le_rpow (abs_nonneg _) hA hs).trans
    (sum_power_bound _ _ s (abs_nonneg _) (abs_nonneg _) hs)
  have h := hS.trans (mul_le_mul_of_nonneg_left (add_le_add hF hP') (Real.rpow_nonneg (by norm_num) s))
  convert h using 1 <;> ring

theorem quadratic_measurable {d : ℕ} [mΩ : MeasurableSpace Ω]
    (A : Ω → Mat d) (x : Ω → Vec d) (hA : Measurable A) (hx : Measurable x) :
    Measurable (fun ω => x ω ⬝ᵥ (A ω *ᵥ x ω)) :=
  measurable_dot_product d x _ hx (measurable_matrix_mulVec d A x hA hx)

theorem random_cross_moment {d : ℕ} (m₀ mᵣ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m₀ ≤ mᵣ) (hr : mᵣ ≤ mΩ)
    (E₀ : Ω → Mat d) (E : ℕ → Ω → Mat d) (a N₀ : Ω → Vec d) (N : ℕ → Ω → Vec d)
    (hE₀m : Measurable E₀) (hEm : ∀ n, Measurable (E n))
    (ham : Measurable a) (hN₀m : Measurable N₀) (hNm : ∀ n, Measurable (N n))
    (h₀ : ∀ ω, (E₀ ω).PosDef) (hE : ∀ n ω, (E n ω).PosDef)
    (hle : ∀ n ω v, v ⬝ᵥ (E₀ ω *ᵥ v) ≤ v ⬝ᵥ (E n ω *ᵥ v))
    (D : Ω → ℝ) (hDm : Measurable[m₀] D) (hD : ∀ ω, 0 ≤ D ω)
    (ha : ∀ ω, a ω ⬝ᵥ ((E₀ ω)⁻¹ *ᵥ a ω) ≤ D ω)
    (s KX KY : ℝ) (hs : 0 < s) (hKX : 0 ≤ KX) (hKY : 0 ≤ KY)
    (hfuture : positiveConditionalMoment mᵣ μ (fun ω => ⨆ n : ℕ,
      ENNReal.ofReal ((((E n ω)⁻¹ *ᵥ (N n ω - N₀ ω)) ⬝ᵥ
        (E₀ ω *ᵥ ((E n ω)⁻¹ *ᵥ (N n ω - N₀ ω)))) ^ (s / 2))) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal KX)
    (hpast : positiveConditionalMoment m₀ μ (fun ω =>
      ENNReal.ofReal ((N₀ ω ⬝ᵥ ((E₀ ω)⁻¹ *ᵥ N₀ ω)) ^ (s / 2))) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal KY) :
    positiveConditionalMoment m₀ μ (fun ω => ⨆ n : ℕ,
      ENNReal.ofReal (|a ω ⬝ᵥ ((E n ω)⁻¹ *ᵥ N n ω)| ^ s)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (2 ^ s * (KX + KY) * D ω ^ (s / 2)) := by
  letI : MeasurableSpace Ω := mΩ
  let X : Ω → ℝ≥0∞ := fun ω => ⨆ n : ℕ, ENNReal.ofReal
    ((((E n ω)⁻¹ *ᵥ (N n ω - N₀ ω)) ⬝ᵥ
      (E₀ ω *ᵥ ((E n ω)⁻¹ *ᵥ (N n ω - N₀ ω)))) ^ (s / 2))
  let Y : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal ((N₀ ω ⬝ᵥ ((E₀ ω)⁻¹ *ᵥ N₀ ω)) ^ (s / 2))
  let Z : Ω → ℝ≥0∞ := fun ω => ⨆ n : ℕ, ENNReal.ofReal (|a ω ⬝ᵥ ((E n ω)⁻¹ *ᵥ N n ω)| ^ s)
  let W : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (2 ^ s * D ω ^ (s / 2))
  have hX : Measurable X := Measurable.iSup fun n =>
    ((quadratic_measurable E₀ _ hE₀m (measurable_matrix_mulVec d _ _
      ((measurable_matrix_inverse d).comp (hEm n)) ((hNm n).sub hN₀m))).pow_const (s / 2)).ennreal_ofReal
  have hY : Measurable Y := ((quadratic_measurable _ N₀
    ((measurable_matrix_inverse d).comp hE₀m) hN₀m).pow_const (s / 2)).ennreal_ofReal
  have hZ : Measurable Z := Measurable.iSup fun n =>
    ((continuous_abs.measurable.comp (measurable_dot_product d a _ ham
      (measurable_matrix_mulVec d _ _ ((measurable_matrix_inverse d).comp (hEm n)) (hNm n)))).pow_const s).ennreal_ofReal
  have hW : Measurable[m₀] W := (measurable_const.mul (hDm.pow_const (s / 2))).ennreal_ofReal
  have hdom : Z ≤ᵐ[μ] fun ω => W ω * (X ω + Y ω) := ae_of_all μ fun ω => by
    apply iSup_le
    intro n
    have h := ENNReal.ofReal_le_ofReal
      (restarted_pairing_power (E₀ ω) (E n ω) (a ω) (N₀ ω) (N n ω) (D ω) s
        (h₀ ω) (hE n ω) (hD ω) hs.le (ha ω) (hle n ω))
    have hF0 : 0 ≤ ((E n ω)⁻¹ *ᵥ (N n ω - N₀ ω)) ⬝ᵥ
        (E₀ ω *ᵥ ((E n ω)⁻¹ *ᵥ (N n ω - N₀ ω))) := by
      simpa only [star_trivial] using (h₀ ω).posSemidef.2 ((E n ω)⁻¹ *ᵥ (N n ω - N₀ ω))
    have hP0 : 0 ≤ N₀ ω ⬝ᵥ ((E₀ ω)⁻¹ *ᵥ N₀ ω) := by
      simpa only [star_trivial] using (h₀ ω).inv.posSemidef.2 (N₀ ω)
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by norm_num) s) (Real.rpow_nonneg (hD ω) _)),
      ENNReal.ofReal_add (Real.rpow_nonneg hF0 _) (Real.rpow_nonneg hP0 _)] at h
    exact h.trans (mul_le_mul_left' (add_le_add_right (le_iSup (fun n => ENNReal.ofReal
      ((((E n ω)⁻¹ *ᵥ (N n ω - N₀ ω)) ⬝ᵥ
        (E₀ ω *ᵥ ((E n ω)⁻¹ *ᵥ (N n ω - N₀ ω)))) ^ (s / 2))) n) _) _)
  have h := conditional_restart_bound m₀ mᵣ μ hm hr Z X Y W hZ hX hY hW
    (ENNReal.ofReal KX) (ENNReal.ofReal KY) hdom hfuture hpast
  filter_upwards [h] with ω hω
  have he : W ω * (ENNReal.ofReal KX + ENNReal.ofReal KY) =
      ENNReal.ofReal (2 ^ s * (KX + KY) * D ω ^ (s / 2)) := by
    rw [← ENNReal.ofReal_add hKX hKY, ← ENNReal.ofReal_mul
      (mul_nonneg (Real.rpow_nonneg (by norm_num) s) (Real.rpow_nonneg (hD ω) _))]
    congr 1; ring
  exact hω.trans_eq he

end Paper002.Moment
