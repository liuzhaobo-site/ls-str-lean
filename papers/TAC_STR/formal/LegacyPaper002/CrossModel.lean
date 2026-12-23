import LegacyPaper002.RestartInduction

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace Paper002.Moment
universe u

theorem sqrt_energy {d : ℕ} (A : Mat d) (hA : A.PosDef) (x : Vec d) :
    ‖WithLp.toLp 2 (CFC.sqrt A *ᵥ x)‖ ^ 2 = x ⬝ᵥ (A *ᵥ x) := by
  rw [← coordinate_square_euclidean]
  have he (y : Vec d) : coordinateSquare y = y ⬝ᵥ y := by simp [coordinateSquare,dotProduct,pow_two]
  rw [he, symmetric_action (CFC.sqrt A) (CFC.sqrt A *ᵥ x) x hA.posDef_sqrt,
    mulVec_mulVec, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]

theorem sqrt_energy_power {d : ℕ} (A : Mat d) (hA : A.PosDef) (x : Vec d) (p : ℝ) :
    ‖WithLp.toLp 2 (CFC.sqrt A *ᵥ x)‖ ^ p = (x ⬝ᵥ (A *ᵥ x)) ^ (p/2) := by
  rw [← sqrt_energy A hA x, ← Real.rpow_natCast_mul (norm_nonneg _) 2 (p/2)]
  congr 1
  norm_num
  <;> ring

namespace InverseMomentModel
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}

theorem information_positive (M : InverseMomentModel μ F d K c p C₂ Cₛ) (n : ℕ) (ω : Ω) :
    (M.information n ω).PosDef :=
  information_prefix_positive _ (M.prior_positive ω) _ (fun j => M.actual_positive j ω) n

theorem information_increasing (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (r n : ℕ) (ω : Ω) (x : Vec d) :
    x ⬝ᵥ (M.information r ω *ᵥ x) ≤ x ⬝ᵥ (M.information (r+n) ω *ᵥ x) := by
  simp only [information]
  rw [information_prefix_restart]
  simp only [information_prefix_quadratic]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => by
    simpa only [star_trivial] using (M.actual_positive (r+j) ω).2 x))

theorem selected_information_measurable (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (τ : Ω → ℕ) (hτ : Measurable τ) : Measurable (fun ω => M.information (τ ω) ω) :=
  measurable_natural_selection M.information M.information_measurable τ hτ

theorem selected_score_measurable (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (τ : Ω → ℕ) (hτ : Measurable τ) : Measurable (fun ω => M.score (τ ω) ω) :=
  measurable_natural_selection M.score
    (fun n => (M.martingale.stronglyMeasurable n).measurable.mono (F.le n) le_rfl) τ hτ

theorem fixed_time_energy (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (hK : 0 ≤ K) (hc : 0 < c) (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (τ : Ω → ℕ) (hτ : Measurable[F 0] τ) :
    positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal
      ((M.score (τ ω) ω ⬝ᵥ ((M.information (τ ω) ω)⁻¹ *ᵥ M.score (τ ω) ω)) ^ (p/2))) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal ((c⁻¹) ^ (p/2) * vectorConstant d p C₂ Cₛ * K ^ (p/2)) :=
  fixed_time_energy_moment F M.prior M.prior_measurable M.prior_positive
    M.known M.actual M.known_measurable M.known_positive M.actual_measurable M.actual_positive
    K c p C₂ Cₛ hK hc hp hC₂ hCₛ M.dominated M.lower M.score M.martingale M.zero M.second M.high τ hτ

end InverseMomentModel

/-- Actual D.8, with the original strict dimension IH and no assumed D.6/D.7 bounds. -/
theorem cross_from_dimension_induction (ambient d : ℕ) (hd : d < ambient)
    (K c p C₂ Cₛ : ℝ) (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (ih : InverseMomentBelow.{u} ambient p C₂ Cₛ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (M : InverseMomentModel μ F d K c p C₂ Cₛ)
      (τ : Ω → ℕ) (_ : Measurable[F 0] τ)
      (a : Ω → Vec d) (_ : Measurable a) (D : Ω → ℝ) (_ : Measurable[F 0] D)
      (_ : ∀ ω, a ω ⬝ᵥ ((M.information (τ ω) ω)⁻¹ *ᵥ a ω) ≤ D ω),
      positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ,
        ENNReal.ofReal (|a ω ⬝ᵥ ((M.information (τ ω+n) ω)⁻¹ *ᵥ M.score (τ ω+n) ω)| ^ p)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (C * D ω ^ (p/2)) := by
  obtain ⟨CX,hCX,hall⟩ := ih d hd K (c/K) hK
    (restart_constant_range K c hK hc hc1).1 (restart_constant_range K c hK hc hc1).2
  let CY := max ((c⁻¹) ^ (p/2) * vectorConstant d p C₂ Cₛ * K ^ (p/2)) 0
  refine ⟨2 ^ p * (CX+CY), mul_nonneg (Real.rpow_nonneg (by norm_num) _) (add_nonneg hCX (le_max_right _ _)), ?_⟩
  intro Ω mΩ μ inst F M τ hτ a ham D hDm ha
  have hτa : Measurable τ := hτ.mono (F.le 0) le_rfl
  let E₀ := fun ω => M.information (τ ω) ω
  let E := fun n ω => M.information (τ ω+n) ω
  let N₀ := fun ω => M.score (τ ω) ω
  let N := fun n ω => M.score (τ ω+n) ω
  have hE₀m : Measurable E₀ := M.selected_information_measurable τ hτa
  have hEm (n : ℕ) : Measurable (E n) := M.selected_information_measurable _ (hτa.add measurable_const)
  have hN₀m : Measurable N₀ := M.selected_score_measurable τ hτa
  have hNm (n : ℕ) : Measurable (N n) := M.selected_score_measurable _ (hτa.add measurable_const)
  have hE₀ (ω : Ω) : (E₀ ω).PosDef := M.information_positive (τ ω) ω
  have hE (n : ℕ) (ω : Ω) : (E n ω).PosDef := M.information_positive (τ ω+n) ω
  have hD (ω : Ω) : 0 ≤ D ω := by
    have h := (hE₀ ω).inv.posSemidef.2 (a ω)
    have h0 : 0 ≤ a ω ⬝ᵥ ((E₀ ω)⁻¹ *ᵥ a ω) := by simpa only [star_trivial] using h
    exact h0.trans (ha ω)
  have hfixed (r : ℕ) : positiveConditionalMoment (F r) μ (M.futureMaximum r) ≤ᵐ[μ] fun _ => ENNReal.ofReal CX := by
    have h := @hall Ω mΩ μ inst (restartedFiltration F r) (M.restart hK hc r)
    simpa only [restartedFiltration, Nat.add_zero, InverseMomentModel.restart_maximum] using h
  obtain ⟨hstop,hfuture⟩ := positive_moment_random_initial_time μ F τ hτ M.futureMaximum
    M.future_maximum_measurable (ENNReal.ofReal CX) hfixed
  have hX : Measurable (fun ω => M.futureMaximum (τ ω) ω) :=
    measurable_natural_selection M.futureMaximum M.future_maximum_measurable τ hτa
  have hfuture₀ := positive_moment_bound_tower (F 0) hstop.measurableSpace μ
    (hstop.le_measurableSpace_of_const_le (fun ω => Nat.zero_le (τ ω))) hstop.measurableSpace_le
    _ hX (ENNReal.ofReal CX) hfuture
  have he : (fun ω => M.futureMaximum (τ ω) ω) = (fun ω => ⨆ n : ℕ,
      ENNReal.ofReal ((((E n ω)⁻¹ *ᵥ (N n ω-N₀ ω)) ⬝ᵥ
        (E₀ ω *ᵥ ((E n ω)⁻¹ *ᵥ (N n ω-N₀ ω)))) ^ (p/2))) := by
    funext ω
    apply iSup_congr
    intro n
    congr 1
    exact sqrt_energy_power (E₀ ω) (hE₀ ω) _ p
  rw [he] at hfuture₀
  have hpast := M.fixed_time_energy (le_trans (by norm_num) hK) hc hp hC₂ hCₛ τ hτ
  have hpast' : positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal
      ((N₀ ω ⬝ᵥ ((E₀ ω)⁻¹ *ᵥ N₀ ω)) ^ (p/2))) ≤ᵐ[μ] fun _ => ENNReal.ofReal CY := by
    filter_upwards [hpast] with ω hω
    exact hω.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  exact random_cross_moment (F 0) (F 0) μ le_rfl (F.le 0) E₀ E a N₀ N
    hE₀m hEm ham hN₀m hNm hE₀ hE (fun n ω x => M.information_increasing (τ ω) n ω x)
    D hDm hD ha p CX CY (by linarith) hCX (le_max_right _ _) hfuture₀ hpast'


/-- The actual weighted covariance cross block on a known finite energy interval. -/
noncomputable def intervalCross {Ω : Type*} {d : ℕ} (a z : Ω → ℝ)
    (b : ℕ → Ω → ℝ) (C : ℕ → Ω → Vec d) (T : Ω → ℕ) (ω : Ω) : Vec d :=
  ∑ j ∈ Finset.range (T ω), intervalWeight (a ω) (z ω) (fun j => b j ω) j • C j ω

theorem interval_cross_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (a z : Ω → ℝ) (b : ℕ → Ω → ℝ) (C : ℕ → Ω → Vec d) (T : Ω → ℕ)
    (ha : Measurable a) (hz : Measurable z) (hb : ∀ j, Measurable (b j))
    (hC : ∀ j, Measurable (C j)) (hT : Measurable T) : Measurable (intervalCross a z b C T) := by
  apply measurable_natural_selection
    (fun n ω => ∑ j ∈ Finset.range n, intervalWeight (a ω) (z ω) (fun j => b j ω) j • C j ω) _ T hT
  intro n
  apply Finset.measurable_sum
  intro j _
  exact (interval_weight_measurable a z b ha hz hb j).smul (hC j)

/-- Each actual random interval cell gets its conditional moment from D.6 and D.7. -/
theorem interval_cell_from_induction (ambient d : ℕ) (hd : d < ambient)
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
      (T : Ω → ℕ) (_ : Measurable[F 0] T) (a z : Ω → ℝ)
      (_ : Measurable[F 0] a) (_ : Measurable[F 0] z)
      (_ : ∀ ω, 0 ≤ a ω) (_ : ∀ ω, a ω ≤ z ω),
      positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ, ENNReal.ofReal
        (|intervalCross a z b B T ω ⬝ᵥ
          ((M.information (intervalEnd (a ω) (z ω) (fun j => b j ω) (T ω)+n) ω)⁻¹ *ᵥ
            M.score (intervalEnd (a ω) (z ω) (fun j => b j ω) (T ω)+n) ω)| ^ p)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (C * (z ω-a ω) ^ (p/2)) := by
  obtain ⟨CX,hCX,hcross⟩ := cross_from_dimension_induction ambient d hd K c p C₂ Cₛ
    hK hc hc1 hp hC₂ hCₛ ih
  have hK0 : 0 ≤ K := le_trans (by norm_num) hK
  refine ⟨CX * K ^ (p/2), mul_nonneg hCX (Real.rpow_nonneg hK0 _), ?_⟩
  intro Ω mΩ μ inst F M b hbm hb B hBm δ hblock hδ T hT a z ham hzm ha haz
  let τ : Ω → ℕ := fun ω => intervalEnd (a ω) (z ω) (fun j => b j ω) (T ω)
  have hτ : Measurable[F 0] τ := interval_end_random_measurable (mΩ := F 0) a z b T ham hzm hbm hT
  have hCI : Measurable (intervalCross a z b B T) := interval_cross_measurable a z b B T
    (ham.mono (F.le 0) le_rfl) (hzm.mono (F.le 0) le_rfl)
    (fun j => (hbm j).mono (F.le 0) le_rfl) hBm (hT.mono (F.le 0) le_rfl)
  have hbudget (ω : Ω) : intervalCross a z b B T ω ⬝ᵥ
      ((M.information (τ ω) ω)⁻¹ *ᵥ intervalCross a z b B T ω) ≤ K * (z ω-a ω) := by
    exact interval_cross_energy_at_end (a ω) (z ω) (ha ω) (haz ω) (fun j => b j ω)
      (fun j => hb j ω) (M.prior ω) (M.prior_positive ω) (fun j => M.actual j ω)
      (fun j => B j ω) (fun j => δ j ω) (fun j => hblock j ω) K hK0 (fun j => hδ j ω) (T ω)
  have h := @hcross Ω mΩ μ inst F M τ hτ (intervalCross a z b B T) hCI
    (fun ω => K * (z ω-a ω)) (by exact measurable_const.mul (hzm.sub ham)) hbudget
  filter_upwards [h] with ω hω
  have he : CX * (K * (z ω-a ω)) ^ (p/2) = (CX * K ^ (p/2)) * (z ω-a ω) ^ (p/2) := by
    rw [Real.mul_rpow hK0 (sub_nonneg.mpr (haz ω))]
    ring
  exact hω.trans_eq (congrArg ENNReal.ofReal he)

theorem bordered_submatrix {m d : ℕ} (A : Mat m) (hA : A.IsHermitian)
    (e : Fin d → Fin m) (j : Fin m) :
    bordered (A.submatrix e e) (fun i => A (e i) j) (A j j) =
      A.submatrix (Sum.elim e (fun _ : Fin 1 => j)) (Sum.elim e (fun _ : Fin 1 => j)) := by
  ext i l
  cases i <;> cases l <;> try rfl
  simpa only [star_trivial] using hA.apply _ _

theorem positive_diagonal {d : ℕ} (A : Mat d) (hA : A.PosSemidef) (j : Fin d) : 0 ≤ A j j := by
  have h := hA.2 (Pi.single j 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

theorem dominated_diagonal {d : ℕ} (A H : Mat d) (K : ℝ)
    (h : ∀ x : Vec d, x ⬝ᵥ (A *ᵥ x) ≤ K * (x ⬝ᵥ (H *ᵥ x))) (j : Fin d) :
    A j j ≤ K * H j j := by
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h (Pi.single j 1)

namespace InverseMomentModel
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Filtration ℕ mΩ} {m d : ℕ} {K c p C₂ Cₛ : ℝ}

theorem actual_bordered_positive (M : InverseMomentModel μ F m K c p C₂ Cₛ)
    (e : Fin d ↪ Fin m) (j : Fin m) (n : ℕ) (ω : Ω) :
    (bordered ((M.principal e).actual n ω) (fun i => M.actual n ω (e i) j) (M.actual n ω j j)).PosSemidef := by
  change (bordered ((M.actual n ω).submatrix e e) _ _).PosSemidef
  rw [bordered_submatrix _ (M.actual_positive n ω).1]
  exact (M.actual_positive n ω).submatrix _

theorem actual_cross_measurable (M : InverseMomentModel μ F m K c p C₂ Cₛ)
    (e : Fin d ↪ Fin m) (j : Fin m) (n : ℕ) :
    Measurable (fun ω i => M.actual n ω (e i) j) := by
  apply measurable_pi_lambda
  intro i
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply (e i)).comp (M.actual_measurable n))).mono (F.le n) le_rfl

end InverseMomentModel

end Paper002.Moment
