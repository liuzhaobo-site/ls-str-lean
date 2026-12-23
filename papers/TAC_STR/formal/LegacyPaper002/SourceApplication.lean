import LegacyPaper002.InverseMaximal

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology MatrixOrder

namespace Paper002.Moment.SourceApplication
universe u

theorem square_le_one_add_power (x s : ℝ) (hs : 2 ≤ s) :
    x ^ 2 ≤ 1 + |x| ^ s := by
  by_cases hx : |x| ≤ 1
  · have hsq : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    exact hsq.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg x) s))
  · have hp : |x| ^ (2 : ℝ) ≤ |x| ^ s :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hx)) hs
    rw [Real.rpow_two, sq_abs] at hp
    linarith

theorem square_le_scaled_power (x A s : ℝ) (hA : 0 < A) (hs : 2 ≤ s) :
    x ^ 2 ≤ A + (A / (Real.sqrt A) ^ s) * |x| ^ s := by
  have hr : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have hp := square_le_one_add_power (x / Real.sqrt A) s hs
  rw [div_pow, Real.sq_sqrt hA.le, abs_div, abs_of_pos hr,
    Real.div_rpow (abs_nonneg x) hr.le] at hp
  have h := (div_le_iff₀ hA).1 hp
  nlinarith [show (1 + |x| ^ s / Real.sqrt A ^ s) * A =
      A + (A / Real.sqrt A ^ s) * |x| ^ s by ring]

theorem positive_moment_known {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable[m] X) :
    positiveConditionalMoment m μ X =ᵐ[μ] X := by
  apply positive_moment_unique m μ hm X X (hX.mono hm le_rfl) hX
  exact fun _ _ => rfl

theorem conditional_second_regularized {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X Q : Ω → ℝ) (hX : Measurable X) (hQ : Measurable[m] Q)
    (hQ0 : ∀ ω, 0 ≤ Q ω) (s K ε : ℝ) (hs : 2 < s) (hε : 0 < ε)
    (hhigh : positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|X ω| ^ s)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (K * (Q ω) ^ (s / 2))) :
    positiveConditionalMoment m μ (fun ω => ENNReal.ofReal ((X ω) ^ 2)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal ((1 + max K 0) * (Q ω + ε)) := by
  let A : Ω → ℝ := fun ω => Q ω + ε
  let W : Ω → ℝ := fun ω => A ω / Real.sqrt (A ω) ^ s
  have hA : Measurable[m] A := hQ.add_const ε
  have hAp (ω : Ω) : 0 < A ω := add_pos_of_nonneg_of_pos (hQ0 ω) hε
  have hW : Measurable[m] W := hA.div (hA.sqrt.pow_const s)
  have hW0 (ω : Ω) : 0 ≤ W ω :=
    div_nonneg (hAp ω).le (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hpow : Measurable (fun ω => ENNReal.ofReal (|X ω| ^ s)) :=
    ((continuous_abs.measurable.comp hX).pow_const s).ennreal_ofReal
  have hpoint : (fun ω => ENNReal.ofReal ((X ω) ^ 2)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (A ω) +
        ENNReal.ofReal (W ω) * ENNReal.ofReal (|X ω| ^ s) := by
    apply ae_of_all μ
    intro ω
    change ENNReal.ofReal ((X ω) ^ 2) ≤ ENNReal.ofReal (A ω) +
      ENNReal.ofReal (W ω) * ENNReal.ofReal (|X ω| ^ s)
    rw [← ENNReal.ofReal_mul (hW0 ω),
      ← ENNReal.ofReal_add (hAp ω).le
        (mul_nonneg (hW0 ω) (Real.rpow_nonneg (abs_nonneg _) _))]
    exact ENNReal.ofReal_le_ofReal (square_le_scaled_power _ _ _ (hAp ω) hs.le)
  have hmono := positive_moment_mono m μ hm _ _
    (hX.pow_const 2).ennreal_ofReal
    (((hA.mono hm le_rfl).ennreal_ofReal).add
      (((hW.mono hm le_rfl).ennreal_ofReal).mul hpow)) hpoint
  have hadd := positive_moment_add m μ hm
    (fun ω => ENNReal.ofReal (A ω))
    (fun ω => ENNReal.ofReal (W ω) * ENNReal.ofReal (|X ω| ^ s))
    (hA.mono hm le_rfl).ennreal_ofReal
    (((hW.mono hm le_rfl).ennreal_ofReal).mul hpow)
  have hknown := positive_moment_known m μ hm _ hA.ennreal_ofReal
  have hpull := positive_moment_pullout m μ hm
    (fun ω => ENNReal.ofReal (|X ω| ^ s))
    (fun ω => ENNReal.ofReal (W ω)) hpow hW.ennreal_ofReal
  filter_upwards [hmono, hadd, hknown, hpull, hhigh] with ω hmom hadd hknown hpull hhigh
  rw [hadd, hknown, hpull] at hmom
  have hhigh' : positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|X ω| ^ s)) ω ≤
      ENNReal.ofReal (max K 0 * (Q ω) ^ (s / 2)) :=
    hhigh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_left K 0) (Real.rpow_nonneg (hQ0 ω) _)))
  have hupper := hmom.trans (add_le_add_left (mul_le_mul_left' hhigh' _) _)
  rw [← ENNReal.ofReal_mul (hW0 ω),
    ← ENNReal.ofReal_add (hAp ω).le
      (mul_nonneg (hW0 ω) (mul_nonneg (le_max_right K 0)
        (Real.rpow_nonneg (hQ0 ω) _)))] at hupper
  apply hupper.trans
  apply ENNReal.ofReal_le_ofReal
  have hs0 : 0 ≤ s / 2 := by linarith
  have hq : (Q ω) ^ (s / 2) ≤ (A ω) ^ (s / 2) :=
    Real.rpow_le_rpow (hQ0 ω) (by dsimp [A]; linarith) hs0
  have hK : max K 0 * (Q ω) ^ (s / 2) ≤ max K 0 * (A ω) ^ (s / 2) :=
    mul_le_mul_of_nonneg_left hq (le_max_right K 0)
  have he : Real.sqrt (A ω) ^ s = (A ω) ^ (s / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hAp ω).le]
    congr 1
    ring
  have hcancel : W ω * (max K 0 * (A ω) ^ (s / 2)) = max K 0 * A ω := by
    dsimp [W]
    rw [he]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos (hAp ω) (s / 2))]
  have hmul := mul_le_mul_of_nonneg_left hK (hW0 ω)
  rw [hcancel] at hmul
  dsimp [A] at hmul ⊢
  nlinarith

theorem conditional_second_of_high {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X Q : Ω → ℝ) (hX : Measurable X) (hQ : Measurable[m] Q)
    (hQ0 : ∀ ω, 0 ≤ Q ω) (s K : ℝ) (hs : 2 < s)
    (hhigh : positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|X ω| ^ s)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (K * (Q ω) ^ (s / 2))) :
    positiveConditionalMoment m μ (fun ω => ENNReal.ofReal ((X ω) ^ 2)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal ((1 + max K 0) * Q ω) := by
  have hbound (n : ℕ) := conditional_second_regularized m μ hm X Q hX hQ hQ0 s K
    (1 / ((n : ℝ) + 1)) hs (by positivity) hhigh
  have hall := ae_all_iff.2 hbound
  filter_upwards [hall] with ω hω
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
      ((1 + max K 0) * (Q ω + 1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (ENNReal.ofReal ((1 + max K 0) * Q ω))) := by
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (f := fun n : ℕ => (1 + max K 0) * (Q ω + 1 / ((n : ℝ) + 1)))
    simpa only [add_zero] using
      (tendsto_const_nhds.mul (tendsto_const_nhds.add
        tendsto_one_div_add_atTop_nhds_zero_nat) :
        Tendsto (fun n : ℕ => (1 + max K 0) * (Q ω + 1 / ((n : ℝ) + 1))) atTop
          (𝓝 ((1 + max K 0) * (Q ω + 0))))
  exact ge_of_tendsto (x := (atTop : Filter ℕ)) hlim (Eventually.of_forall hω)

theorem original_fir_maximal (d : ℕ) (K c s Ks : ℝ)
    (hK : 1 ≤ K) (hc : 0 < c) (hs : 2 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (A₀ : Ω → Mat d) (H D : ℕ → Ω → Mat d) (N : ℕ → Ω → Vec d),
      Measurable[F 0] A₀ → (∀ ω, (A₀ ω).PosDef) →
      (∀ j, Measurable[F 0] (H j)) → (∀ j ω, (H j ω).PosSemidef) →
      (∀ j, Measurable[F j] (D j)) → (∀ j ω, (D j ω).PosSemidef) →
      (∀ j ω x, x ⬝ᵥ (D j ω *ᵥ x) ≤ K * (x ⬝ᵥ (H j ω *ᵥ x))) →
      (∀ n ω x, c * (x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => H j ω) n *ᵥ x)) ≤
        x ⬝ᵥ (informationPrefix (A₀ ω) (fun j => D j ω) n *ᵥ x)) →
      Martingale N F μ → (∀ ω, N 0 ω = 0) →
      (∀ n (a : Ω → Vec d), Measurable[F n] a →
        positiveConditionalMoment (F n) μ
          (fun ω => ENNReal.ofReal (|a ω ⬝ᵥ (N (n+1) ω - N n ω)| ^ s)) ≤ᵐ[μ]
          fun ω => ENNReal.ofReal (Ks * (a ω ⬝ᵥ (D n ω *ᵥ a ω)) ^ (s/2))) →
      (positiveConditionalMoment (F 0) μ
        (fun ω => ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2
          (CFC.sqrt (A₀ ω) *ᵥ ((informationPrefix (A₀ ω) (fun j => D j ω) n)⁻¹ *ᵥ N n ω))‖ ^ s))
        ≤ᵐ[μ] fun _ => ENNReal.ofReal C) ∧
      (∀ L : ℝ, 0 < L → (∀ ω, quadraticLower L (A₀ ω)) →
        positiveConditionalMoment (F 0) μ
          (fun ω => ⨆ n : ℕ, ENNReal.ofReal
            (‖WithLp.toLp 2 ((informationPrefix (A₀ ω) (fun j => D j ω) n)⁻¹ *ᵥ N n ω)‖ ^ s))
          ≤ᵐ[μ] fun _ => ENNReal.ofReal (C * L ^ (-s/2))) := by
  have hcp : 0 < min c 1 := lt_min hc zero_lt_one
  obtain ⟨C, hC, hmain⟩ := known_increment_maximal.{u} d K (min c 1) s
    (1 + max Ks 0) Ks hK hcp (min_le_right c 1) hs
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ μ inst F A₀ H D N hA₀ hA₀pos hH hHpos hD hDpos hdom hlower hN hzero hhigh
  let M : InverseMomentModel μ F d K (min c 1) s (1 + max Ks 0) Ks := {
    prior := A₀
    known := H
    actual := D
    score := N
    prior_measurable := hA₀
    prior_positive := hA₀pos
    known_measurable := hH
    known_positive := hHpos
    actual_measurable := hD
    actual_positive := hDpos
    dominated := hdom
    lower := by
      intro n ω x
      apply le_trans _ (hlower n ω x)
      apply mul_le_mul_of_nonneg_right (min_le_left c 1)
      simpa only [star_trivial] using
        (information_prefix_positive _ (hA₀pos ω) _ (fun j => hHpos j ω) n).posSemidef.2 x
    martingale := hN
    zero := hzero
    second := by
      intro n a ha
      have ha' : Measurable a := ha.mono (F.le n) le_rfl
      have hNm : Measurable (fun ω => N (n+1) ω - N n ω) :=
        ((hN.stronglyMeasurable (n+1)).measurable.mono (F.le (n+1)) le_rfl).sub
          ((hN.stronglyMeasurable n).measurable.mono (F.le n) le_rfl)
      have hXm : Measurable (fun ω => a ω ⬝ᵥ (N (n+1) ω - N n ω)) :=
        measurable_dot_product d a _ ha' hNm
      have hQm : Measurable[F n] (fun ω => a ω ⬝ᵥ (D n ω *ᵥ a ω)) := by
        exact @measurable_dot_product Ω (F n) d a _ ha
          (@measurable_matrix_mulVec Ω (F n) d (D n) a (hD n) ha)
      exact conditional_second_of_high (F n) μ (F.le n) _ _ hXm hQm
        (fun ω => by simpa only [star_trivial] using (hDpos n ω).2 (a ω)) s Ks hs (hhigh n a ha)
    high := hhigh
  }
  exact @hmain Ω mΩ μ inst F M

end Paper002.Moment.SourceApplication
