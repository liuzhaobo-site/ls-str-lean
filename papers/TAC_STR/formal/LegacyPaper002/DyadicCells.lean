import LegacyPaper002.FiniteCell

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace Paper002.Moment
universe u

noncomputable def dyadicCellMaximum {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}
    (M : InverseMomentModel μ F d K c p C₂ Cₛ) (b : ℕ → Ω → ℝ)
    (B : ℕ → Ω → Vec d) (T : Ω → ℕ) (D : Ω → ℝ) (k : ℕ) (j : Fin (2^k)) : Ω → ℝ :=
  let a := fun ω => cellLeft (D ω) k j.val
  let z := fun ω => cellLeft (D ω) k (j.val+1)
  finiteTailMaximum (fun t ω => |intervalCross a z b B T ω ⬝ᵥ
    ((M.information t ω)⁻¹ *ᵥ M.score t ω)|)
    (fun ω => intervalEnd (a ω) (z ω) (fun j => b j ω) (T ω)) T

theorem cell_left_nonnegative (D : ℝ) (hD : 0 ≤ D) (k j : ℕ) : 0 ≤ cellLeft D k j :=
  div_nonneg (mul_nonneg hD (Nat.cast_nonneg j)) (pow_nonneg (by norm_num) k)

theorem cell_left_monotone (D : ℝ) (hD : 0 ≤ D) (k : ℕ) : Monotone (cellLeft D k) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) hD)
    (pow_nonneg (by norm_num) k)

theorem cell_width (D : ℝ) (k j : ℕ) : cellLeft D k (j+1)-cellLeft D k j = D/(2 : ℝ)^k := by
  simp only [cellLeft,Nat.cast_add,Nat.cast_one]
  ring

theorem cell_width_power (D p : ℝ) (hD : 0 ≤ D) (k : ℕ) :
    (D/(2 : ℝ)^k) ^ (p/2) = D ^ (p/2) * ((2 : ℝ)^(-p/2))^k := by
  rw [Real.div_rpow hD (pow_nonneg (by norm_num) k)]
  have he : ((2 : ℝ)^k)^(p/2) = ((2 : ℝ)^(p/2))^k := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [he,div_eq_mul_inv,← inv_pow]
  have hi : ((2 : ℝ)^(p/2))⁻¹ = (2 : ℝ)^(-p/2) := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [hi]

theorem dyadic_cells_from_induction (ambient d : ℕ) (hd : d < ambient)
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
      (T : Ω → ℕ) (_ : Measurable[F 0] T) (D : Ω → ℝ)
      (_ : Measurable[F 0] D) (_ : ∀ ω, 0 ≤ D ω) (k : ℕ) (j : Fin (2^k)),
      positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal
        (dyadicCellMaximum M b B T D k j ω ^ p)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (C * D ω ^ (p/2)) * ENNReal.ofReal (((2 : ℝ)^(-p/2))^k) := by
  obtain ⟨C,hC,hbound⟩ := finite_interval_cell_from_induction ambient d hd K c p C₂ Cₛ
    hK hc hc1 hp hC₂ hCₛ ih
  refine ⟨C,hC,?_⟩
  intro Ω mΩ μ inst F M b hbm hb B hBm δ hblock hδ T hT D hDm hD k j
  let a := fun ω => cellLeft (D ω) k j.val
  let z := fun ω => cellLeft (D ω) k (j.val+1)
  have ham : Measurable[F 0] a := (hDm.mul_const _).div_const _
  have hzm : Measurable[F 0] z := (hDm.mul_const _).div_const _
  have h := @hbound Ω mΩ μ inst F M b hbm hb B hBm δ hblock hδ T hT a z ham hzm
    (fun ω => cell_left_nonnegative _ (hD ω) _ _)
    (fun ω => cell_left_monotone _ (hD ω) k (Nat.le_succ _))
  filter_upwards [h] with ω hω
  dsimp only [a,z] at hω
  rw [cell_width,cell_width_power _ _ (hD ω),← mul_assoc,
    ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg (hD ω) _))] at hω
  exact hω

theorem dyadic_cell_nonnegative {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}
    (M : InverseMomentModel μ F d K c p C₂ Cₛ) (b : ℕ → Ω → ℝ)
    (B : ℕ → Ω → Vec d) (T : Ω → ℕ) (D : Ω → ℝ) (k : ℕ) (j : Fin (2^k)) (ω : Ω) :
    0 ≤ dyadicCellMaximum M b B T D k j ω := by
  unfold dyadicCellMaximum
  exact finite_tail_nonnegative _ (fun _ _ => abs_nonneg _) _ _ ω

theorem dyadic_cell_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}
    (M : InverseMomentModel μ F d K c p C₂ Cₛ) (b : ℕ → Ω → ℝ)
    (B : ℕ → Ω → Vec d) (T : Ω → ℕ) (D : Ω → ℝ)
    (hb : ∀ j, Measurable (b j)) (hB : ∀ j, Measurable (B j))
    (hT : Measurable T) (hD : Measurable D) (k : ℕ) (j : Fin (2^k)) :
    Measurable (dyadicCellMaximum M b B T D k j) := by
  let a := fun ω => cellLeft (D ω) k j.val
  let z := fun ω => cellLeft (D ω) k (j.val+1)
  have ha : Measurable a := (hD.mul_const _).div_const _
  have hz : Measurable z := (hD.mul_const _).div_const _
  exact finite_tail_measurable _ (fun t => M.pairing_measurable _
    (interval_cross_measurable a z b B T ha hz hb hB hT) (fun _ => t) measurable_const)
    _ T (interval_end_random_measurable a z b T ha hz hb hT) hT

theorem interval_cross_pairing {Ω : Type*} {d : ℕ} (a z : Ω → ℝ)
    (b : ℕ → Ω → ℝ) (B : ℕ → Ω → Vec d) (T : Ω → ℕ) (ω : Ω) (v : Vec d) :
    intervalCross a z b B T ω ⬝ᵥ v =
      intervalSum (a ω) (z ω) (fun j => b j ω) (fun j => B j ω ⬝ᵥ v) (T ω) := by
  simp only [intervalCross,intervalSum,sum_dotProduct,smul_dotProduct,smul_eq_mul]

end Paper002.Moment
