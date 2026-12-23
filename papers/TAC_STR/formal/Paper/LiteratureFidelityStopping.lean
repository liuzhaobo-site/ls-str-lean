import Paper.MatrixDeviation

set_option autoImplicit false

namespace GramCov.LiteratureFidelity

open Matrix RLS MeasureTheory Filter
open scoped GramCov MatrixOrder Matrix.Norms.Operator ProbabilityTheory Topology

-- Supporting step for the all-time order comparison in main.tex:454-465.
-- The potential and its supermartingale property must be constructed separately.
theorem conditional_order_crossing_of_positive_potential
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) {d : ℕ} (A : ℕ → Ω → Mat d)
    (hA : ∀ n, Measurable (A n)) (R C B : ℝ) (hC : 0 < C)
    (S : ℕ → Ω → ℝ) (hS : Supermartingale S ℱ μ)
    (hn : ∀ n ω, 0 ≤ S n ω) (h0 : S 0 = fun _ => B)
    (hcross : ∀ ω, (∃ n, ¬ A n ω ≤ R • (1 : Mat d)) →
      ∃ n, C⁻¹ ≤ S n ω) :
    μ[({ω | ∃ n, ¬ A n ω ≤ R • (1 : Mat d)}.indicator (fun _ => (1 : ℝ))) | ℱ 0]
      ≤ᵐ[μ] fun _ => C * B := by
  classical
  let Bad : Set Ω := {ω | ∃ n, ¬ A n ω ≤ R • (1 : Mat d)}
  let Cross : Set Ω := {ω | ∃ n, C⁻¹ ≤ S n ω}
  have hBad : MeasurableSet Bad := by
    have he : Bad = ⋃ n, {ω | ¬ A n ω ≤ R • (1 : Mat d)} := by
      ext ω
      simp [Bad]
    rw [he]
    exact MeasurableSet.iUnion fun n => matrix_order_failure_measurable (A n) (hA n) _
  have hCross : MeasurableSet Cross := by
    have he : Cross = ⋃ n, {ω | C⁻¹ ≤ S n ω} := by
      ext ω
      simp [Cross]
    rw [he]
    exact MeasurableSet.iUnion fun n => measurableSet_le measurable_const
      (((hS.stronglyMeasurable n).mono (ℱ.le n)).measurable)
  have hiBad : Integrable (Bad.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hBad
  have hiCross : Integrable (Cross.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hCross
  have hsub : Bad.indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ]
      Cross.indicator (fun _ => (1 : ℝ)) := by
    apply Eventually.of_forall
    intro ω
    by_cases hb : ω ∈ Bad
    · have hc : ω ∈ Cross := hcross ω hb
      simp [Set.indicator_of_mem hb, Set.indicator_of_mem hc]
    · simp [Set.indicator_of_notMem hb, Set.indicator_nonneg (fun _ _ => zero_le_one)]
  have hmono := condExp_mono (m := ℱ 0) hiBad hiCross hsub
  have hbound := supermartingale_all_time_crossing μ ℱ S hS hn C⁻¹
    (inv_nonneg.mpr hC.le)
  rw [h0] at hbound
  have he : Cross.indicator (fun _ => C⁻¹) =
      C⁻¹ • Cross.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases hc : ω ∈ Cross <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hc]
  change μ[Cross.indicator (fun _ => C⁻¹) | ℱ 0] ≤ᵐ[μ] (fun _ => B) at hbound
  rw [he] at hbound
  filter_upwards [hmono, hbound,
    condExp_smul (μ := μ) C⁻¹ (Cross.indicator (fun _ => (1 : ℝ))) (ℱ 0)]
      with ω hmono hbound hscale
  rw [hscale] at hbound
  change C⁻¹ * μ[Cross.indicator (fun _ => (1 : ℝ)) | ℱ 0] ω ≤ B at hbound
  have hh := mul_le_mul_of_nonneg_left hbound hC.le
  have hh' : μ[Cross.indicator (fun _ => (1 : ℝ)) | ℱ 0] ω ≤ C * B := by
    simpa only [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] using hh
  exact hmono.trans hh'

theorem conditional_resolvent_order_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) {d : ℕ} (A : ℕ → Ω → Mat d)
    (hA : ∀ n, Measurable (A n)) (R C : ℝ) (hC : 0 < C)
    (S : ℕ → Ω → ℝ) (hS : Supermartingale S ℱ μ)
    (hn : ∀ n ω, 0 ≤ S n ω)
    (h0 : S 0 = fun _ => (d : ℝ) / (R + C))
    (hcross : ∀ ω, (∃ n, ¬ A n ω ≤ R • (1 : Mat d)) →
      ∃ n, C⁻¹ ≤ S n ω) :
    μ[({ω | ∃ n, ¬ A n ω ≤ R • (1 : Mat d)}.indicator (fun _ => (1 : ℝ))) | ℱ 0]
      ≤ᵐ[μ] fun _ => C * (d : ℝ) / (R + C) := by
  simpa only [mul_div_assoc] using conditional_order_crossing_of_positive_potential
    μ ℱ A hA R C ((d : ℝ) / (R + C)) hC S hS hn h0 hcross

theorem resolvent_remainder_choice (C η : ℝ) (d : ℕ) (hC : 0 < C) (hη : 0 < η) :
    C * (d : ℝ) / (C * (d : ℝ) / η + C) ≤ η := by
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hden : 0 < C * (d : ℝ) / η + C :=
    add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg hC.le hd) hη.le) hC
  apply (div_le_iff₀ hden).mpr
  rw [mul_add]
  have hc : η * (C * (d : ℝ) / η) = C * (d : ℝ) := by
    field_simp
  rw [hc]
  exact le_add_of_nonneg_right (mul_nonneg hη.le hC.le)

theorem conditional_uniform_order_good_probability
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) {d : ℕ} (A : ℕ → Ω → Mat d)
    (hA : ∀ n, Measurable (A n)) (R η : ℝ)
    (hbad : μ[({ω | ∃ n, ¬ A n ω ≤ R • (1 : Mat d)}.indicator
      (fun _ => (1 : ℝ))) | ℱ 0] ≤ᵐ[μ] fun _ => η) :
    (fun _ => 1 - η) ≤ᵐ[μ]
      μ[({ω | ∀ n, A n ω ≤ R • (1 : Mat d)}.indicator
        (fun _ => (1 : ℝ))) | ℱ 0] := by
  classical
  let Bad : Set Ω := {ω | ∃ n, ¬ A n ω ≤ R • (1 : Mat d)}
  let Good : Set Ω := {ω | ∀ n, A n ω ≤ R • (1 : Mat d)}
  have hBad : MeasurableSet Bad := by
    have he : Bad = ⋃ n, {ω | ¬ A n ω ≤ R • (1 : Mat d)} := by
      ext ω
      simp [Bad]
    rw [he]
    exact MeasurableSet.iUnion fun n => matrix_order_failure_measurable (A n) (hA n) _
  have hiBad : Integrable (Bad.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hBad
  have he : Good.indicator (fun _ => (1 : ℝ)) =
      (fun _ => (1 : ℝ)) - Bad.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases hg : ω ∈ Good
    · have hb : ω ∉ Bad := by simpa only [Good, Bad, Set.mem_setOf_eq,
        not_exists, not_not] using hg
      simp [Set.indicator_of_mem hg, Set.indicator_of_notMem hb]
    · have hb : ω ∈ Bad := by simpa only [Good, Bad, Set.mem_setOf_eq,
        not_forall, not_not] using hg
      simp [Set.indicator_of_notMem hg, Set.indicator_of_mem hb]
  change (fun _ => 1 - η) ≤ᵐ[μ] μ[Good.indicator (fun _ => (1 : ℝ)) | ℱ 0]
  rw [he]
  filter_upwards [hbad, condExp_sub (integrable_const (1 : ℝ)) hiBad (ℱ 0)]
    with ω hb hsub
  simp only [condExp_const (ℱ.le 0), Pi.sub_apply] at hsub
  rw [hsub]
  linarith

end GramCov.LiteratureFidelity
