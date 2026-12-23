import LegacyPaper002.DyadicAssembly

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace Paper002.Moment
universe u

noncomputable def crossBlockMaximum {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}
    (M : InverseMomentModel μ F d K c p C₂ Cₛ) (C₀ : Ω → Vec d)
    (B : ℕ → Ω → Vec d) (T : Ω → ℕ) : Ω → ℝ :=
  finiteTailMaximum (fun t ω => |(C₀ ω+∑ j ∈ Finset.range t, B j ω) ⬝ᵥ
    ((M.information t ω)⁻¹ *ᵥ M.score t ω)|) (fun _ => 0) T

theorem cross_block_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}
    (M : InverseMomentModel μ F d K c p C₂ Cₛ) (C₀ : Ω → Vec d)
    (B : ℕ → Ω → Vec d) (T : Ω → ℕ) (hC₀ : Measurable C₀)
    (hB : ∀ j, Measurable (B j)) (hT : Measurable T) : Measurable (crossBlockMaximum M C₀ B T) := by
  exact finite_tail_measurable _ (fun t => M.pairing_measurable _
    (hC₀.add (Finset.measurable_sum _ (fun j _ => hB j))) (fun _ => t) measurable_const) _ T measurable_const hT

theorem cross_block_pointwise {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}
    (M : InverseMomentModel μ F d K c p C₂ Cₛ) (C₀ : Ω → Vec d)
    (B : ℕ → Ω → Vec d) (T : Ω → ℕ) (hp : 0 < p) (ω : Ω) :
    ENNReal.ofReal (crossBlockMaximum M C₀ B T ω ^ p) ≤ ENNReal.ofReal (2^p) *
      ((⨆ n : ℕ, ENNReal.ofReal (|C₀ ω ⬝ᵥ ((M.information n ω)⁻¹ *ᵥ M.score n ω)|^p)) +
        ENNReal.ofReal (crossIncrementMaximum M B T ω ^ p)) := by
  apply finite_tail_power_le _ (fun _ => 0) T p hp ω
  intro t ht
  let v := (M.information t ω)⁻¹ *ᵥ M.score t ω
  have habs := abs_add_le (C₀ ω ⬝ᵥ v) ((∑ j ∈ Finset.range t, B j ω) ⬝ᵥ v)
  have hpw := (Real.rpow_le_rpow (abs_nonneg _) habs hp.le).trans
    (sum_power_bound _ _ p (abs_nonneg _) (abs_nonneg _) hp.le)
  have h := ENNReal.ofReal_le_ofReal hpw
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) p),
    ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) p)] at h
  have hinc := finite_tail_contains
    (fun t ω => |(∑ j ∈ Finset.range t, B j ω) ⬝ᵥ ((M.information t ω)⁻¹ *ᵥ M.score t ω)|)
    (fun _ => 0) T ω t (Nat.zero_le _) ht
  have hincpow := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hinc hp.le)
  have hi := le_iSup (fun n => ENNReal.ofReal (|C₀ ω ⬝ᵥ ((M.information n ω)⁻¹ *ᵥ M.score n ω)|^p)) t
  simpa only [add_dotProduct,v] using h.trans (mul_le_mul_left' (add_le_add hi hincpow) (ENNReal.ofReal (2^p)))

/-- Original D.9: derive the whole time-varying cross block, with strict dimension IH explicit. -/
theorem cross_block_from_induction (ambient d : ℕ) (hd : d < ambient)
    (K c p C₂ Cₛ : ℝ) (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (ih : InverseMomentBelow.{u} ambient p C₂ Cₛ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (M : InverseMomentModel μ F d K c p C₂ Cₛ)
      (b : ℕ → Ω → ℝ) (_ : ∀ j, Measurable[F 0] (b j)) (_ : ∀ j ω, 0 ≤ b j ω)
      (B : ℕ → Ω → Vec d) (_ : ∀ j, Measurable (B j)) (δ : ℕ → Ω → ℝ)
      (_ : ∀ j ω, (bordered (M.actual j ω) (B j ω) (δ j ω)).PosSemidef)
      (_ : ∀ j ω, δ j ω ≤ K * b j ω)
      (T : Ω → ℕ) (_ : Measurable[F 0] T) (D : Ω → ℝ) (_ : Measurable[F 0] D)
      (_ : ∀ ω, energyPrefix (fun j => b j ω) (T ω) ≤ D ω)
      (C₀ : Ω → Vec d) (_ : Measurable C₀)
      (_ : ∀ ω, C₀ ω ⬝ᵥ ((M.prior ω)⁻¹ *ᵥ C₀ ω) ≤ D ω),
      positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (crossBlockMaximum M C₀ B T ω ^ p)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (C * D ω ^ (p/2)) := by
  obtain ⟨CX,hCX,hcross⟩ := cross_from_dimension_induction ambient d hd K c p C₂ Cₛ
    hK hc hc1 hp hC₂ hCₛ ih
  obtain ⟨CY,hCY,hinc⟩ := cross_increment_from_induction ambient d hd K c p C₂ Cₛ
    hK hc hc1 hp hC₂ hCₛ ih
  refine ⟨2^p*(CX+CY),mul_nonneg (Real.rpow_nonneg (by norm_num) p) (add_nonneg hCX hCY),?_⟩
  intro Ω mΩ μ inst F M b hbm hb B hBm δ hblock hδ T hT D hDm hbudget C₀ hC₀ henergy
  have hD (ω : Ω) : 0 ≤ D ω := (energy_prefix_nonnegative _ (fun j => hb j ω) (T ω)).trans (hbudget ω)
  let X := fun ω => ⨆ n : ℕ, ENNReal.ofReal (|C₀ ω ⬝ᵥ ((M.information n ω)⁻¹ *ᵥ M.score n ω)|^p)
  let Y := fun ω => ENNReal.ofReal (crossIncrementMaximum M B T ω ^ p)
  have hXm : Measurable X := Measurable.iSup (fun n =>
    (M.pairing_measurable C₀ hC₀ (fun _ => n) measurable_const).pow_const p |>.ennreal_ofReal)
  have hYm : Measurable Y := ((cross_increment_measurable M B T hBm (hT.mono (F.le 0) le_rfl)).pow_const p).ennreal_ofReal
  have hinit : positiveConditionalMoment (F 0) μ X ≤ᵐ[μ] fun ω => ENNReal.ofReal (CX*D ω^(p/2)) := by
    have h := @hcross Ω mΩ μ inst F M (fun _ => 0) measurable_const C₀ hC₀ D hDm
      (fun ω => by simpa only [InverseMomentModel.information,informationPrefix,Finset.range_zero,Finset.sum_empty,add_zero] using henergy ω)
    simpa only [Nat.zero_add] using h
  have hincr := @hinc Ω mΩ μ inst F M b hbm hb B hBm δ hblock hδ T hT D hDm hD hbudget
  have hmon := positive_moment_mono (F 0) μ (F.le 0) _ _
    ((cross_block_measurable M C₀ B T hC₀ hBm (hT.mono (F.le 0) le_rfl)).pow_const p).ennreal_ofReal
    (measurable_const.mul (hXm.add hYm)) (ae_of_all μ (cross_block_pointwise M C₀ B T (by linarith)))
  have hmul := positive_moment_pullout (F 0) μ (F.le 0) (fun ω => X ω+Y ω)
    (fun _ => ENNReal.ofReal (2^p)) (hXm.add hYm) measurable_const
  have hadd := positive_moment_add (F 0) μ (F.le 0) X Y hXm hYm
  filter_upwards [hinit,hincr,hmon,hmul,hadd] with ω hinit hincr hmon hmul hadd
  rw [hmul,hadd] at hmon
  have hsum := mul_le_mul_left' (add_le_add hinit hincr) (ENNReal.ofReal (2^p))
  have he : ENNReal.ofReal (2^p) * (ENNReal.ofReal (CX*D ω^(p/2))+ENNReal.ofReal (CY*D ω^(p/2))) =
      ENNReal.ofReal ((2^p*(CX+CY))*D ω^(p/2)) := by
    rw [← ENNReal.ofReal_add (mul_nonneg hCX (Real.rpow_nonneg (hD ω) _))
      (mul_nonneg hCY (Real.rpow_nonneg (hD ω) _)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) p)]
    congr 1
    ring
  exact (hmon.trans hsum).trans_eq he

theorem information_cross_prefix {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {m d : ℕ} {K c p C₂ Cₛ : ℝ}
    (M : InverseMomentModel μ F m K c p C₂ Cₛ) (e : Fin d ↪ Fin m) (j : Fin m) (t : ℕ) (ω : Ω) :
    (fun i => M.information t ω (e i) j) =
      (fun i => M.prior ω (e i) j) + ∑ n ∈ Finset.range t, (fun i => M.actual n ω (e i) j) := by
  ext i
  simp only [InverseMomentModel.information,informationPrefix,Matrix.add_apply,Matrix.sum_apply,Pi.add_apply,Finset.sum_apply]

/-- D.9 for the literal original full information matrix and a proper coordinate block. -/
theorem cross_block_principal_maximal (ambient d : ℕ) (hd : d < ambient)
    (K c p C₂ Cₛ : ℝ) (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (ih : InverseMomentBelow.{u} ambient p C₂ Cₛ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (M : InverseMomentModel μ F ambient K c p C₂ Cₛ)
      (e : Fin d ↪ Fin ambient) (j : Fin ambient)
      (T : Ω → ℕ) (_ : Measurable[F 0] T) (D : Ω → ℝ) (_ : Measurable[F 0] D)
      (_ : ∀ ω, energyPrefix (fun n => M.known n ω j j) (T ω) ≤ D ω)
      (_ : ∀ ω, (fun i => M.prior ω (e i) j) ⬝ᵥ
        (((M.prior ω).submatrix e e)⁻¹ *ᵥ (fun i => M.prior ω (e i) j)) ≤ D ω),
      positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal
        (finiteTailMaximum (fun t ω => |(fun i => M.information t ω (e i) j) ⬝ᵥ
          (((M.information t ω).submatrix e e)⁻¹ *ᵥ (fun i => M.score t ω (e i)))|)
          (fun _ => 0) T ω ^ p)) ≤ᵐ[μ] fun ω => ENNReal.ofReal (C*D ω^(p/2)) := by
  obtain ⟨C,hC,hbound⟩ := cross_block_from_induction ambient d hd K c p C₂ Cₛ
    hK hc hc1 hp hC₂ hCₛ ih
  refine ⟨C,hC,?_⟩
  intro Ω mΩ μ inst F M e j T hT D hDm hbudget henergy
  have hbm (n : ℕ) : Measurable[F 0] (fun ω => M.known n ω j j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply j).comp (M.known_measurable n))
  have hC₀m : Measurable (fun ω i => M.prior ω (e i) j) := by
    apply measurable_pi_lambda
    intro i
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply (e i)).comp M.prior_measurable)).mono (F.le 0) le_rfl
  have h := @hbound Ω mΩ μ inst F (M.principal e) (fun n ω => M.known n ω j j) hbm
    (fun n ω => positive_diagonal _ (M.known_positive n ω) j)
    (fun n ω i => M.actual n ω (e i) j) (M.actual_cross_measurable e j)
    (fun n ω => M.actual n ω j j) (M.actual_bordered_positive e j)
    (fun n ω => dominated_diagonal _ _ K (M.dominated n ω) j)
    T hT D hDm hbudget (fun ω i => M.prior ω (e i) j) hC₀m henergy
  have he : (fun t ω => |(fun i => M.information t ω (e i) j) ⬝ᵥ
        (((M.information t ω).submatrix e e)⁻¹ *ᵥ (fun i => M.score t ω (e i)))|) =
      (fun t ω => |((fun i => M.prior ω (e i) j)+∑ n ∈ Finset.range t, (fun i => M.actual n ω (e i) j)) ⬝ᵥ
        (((M.principal e).information t ω)⁻¹ *ᵥ (M.principal e).score t ω)|) := by
    funext t ω
    rw [information_cross_prefix,M.principal_information]
    rfl
  rw [he]
  exact h

end Paper002.Moment
