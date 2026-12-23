import LegacyPaper002.DyadicCells

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace Paper002.Moment
universe u

noncomputable def crossIncrementMaximum {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}
    (M : InverseMomentModel μ F d K c p C₂ Cₛ) (B : ℕ → Ω → Vec d) (T : Ω → ℕ) : Ω → ℝ :=
  finiteTailMaximum (fun t ω => |(∑ j ∈ Finset.range t, B j ω) ⬝ᵥ
    ((M.information t ω)⁻¹ *ᵥ M.score t ω)|) (fun _ => 0) T

theorem cross_increment_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}
    (M : InverseMomentModel μ F d K c p C₂ Cₛ) (B : ℕ → Ω → Vec d) (T : Ω → ℕ)
    (hB : ∀ j, Measurable (B j)) (hT : Measurable T) : Measurable (crossIncrementMaximum M B T) := by
  exact finite_tail_measurable _ (fun t => M.pairing_measurable _
    (Finset.measurable_sum _ (fun j _ => hB j)) (fun _ => t) measurable_const) _ T measurable_const hT

theorem cross_increment_pointwise {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}
    (M : InverseMomentModel μ F d K c p C₂ Cₛ) (b : ℕ → Ω → ℝ)
    (B : ℕ → Ω → Vec d) (T : Ω → ℕ) (D : Ω → ℝ)
    (hb : ∀ j ω, 0 ≤ b j ω) (hB0 : ∀ j ω, b j ω = 0 → B j ω = 0)
    (hD : ∀ ω, 0 ≤ D ω) (hbudget : ∀ ω, energyPrefix (fun j => b j ω) (T ω) ≤ D ω)
    (hp : 0 < p) (ω : Ω) :
    ENNReal.ofReal (crossIncrementMaximum M B T ω ^ p) ≤
      ⨆ N : ℕ, ENNReal.ofReal ((∑ k ∈ Finset.range N,
        dyadicMaximum (dyadicCellMaximum M b B T D) k ω) ^ p) := by
  apply finite_tail_power_le _ (fun _ => 0) T p hp ω
  intro t ht
  let x := energyPrefix (fun j => b j ω) t
  let v := (M.information t ω)⁻¹ *ᵥ M.score t ω
  let q := fun j => B j ω ⬝ᵥ v
  let V := fun k => dyadicMaximum (dyadicCellMaximum M b B T D) k ω
  have hV (k : ℕ) : 0 ≤ V k := by
    let i : Fin (2^k) := ⟨0,pow_pos (by norm_num : (0 : ℕ) < 2) k⟩
    exact (dyadic_cell_nonnegative M b B T D k i ω).trans
      (Finset.le_sup' (fun i => dyadicCellMaximum M b B T D k i ω) (Finset.mem_univ i))
  have hx : 0 ≤ x := energy_prefix_nonnegative _ (fun j => hb j ω) t
  have hxD : x ≤ D ω := (energy_prefix_monotone _ (fun j => hb j ω) ht).trans (hbudget ω)
  have hcell (k j : ℕ) (hj : j < 2^k) (hz : cellLeft (D ω) k (j+1) ≤ x) :
      |intervalSum (cellLeft (D ω) k j) (cellLeft (D ω) k (j+1)) (fun j => b j ω) q (T ω)| ≤ V k := by
    let i : Fin (2^k) := ⟨j,hj⟩
    have hr := interval_end_before_level (cellLeft (D ω) k j) (cellLeft (D ω) k (j+1))
      (fun j => b j ω) (fun j => hb j ω) (T ω) t hz
    have hf := finite_tail_contains
      (fun n ω => |intervalCross (fun ω => cellLeft (D ω) k j) (fun ω => cellLeft (D ω) k (j+1)) b B T ω ⬝ᵥ
        ((M.information n ω)⁻¹ *ᵥ M.score n ω)|)
      (fun ω => intervalEnd (cellLeft (D ω) k j) (cellLeft (D ω) k (j+1)) (fun j => b j ω) (T ω))
      T ω t hr ht
    dsimp only at hf
    rw [interval_cross_pairing] at hf
    exact hf.trans (Finset.le_sup' (fun i => dyadicCellMaximum M b B T D k i ω) (Finset.mem_univ i))
  have hq (j : ℕ) (hj : b j ω = 0) : q j = 0 := by simp only [q,hB0 j ω hj,zero_dotProduct]
  have he := interval_sum_actual_prefix (fun j => b j ω) q (fun j => hb j ω) hq (T ω) t ht
  have h := dyadic_prefix_pointwise_bound (D ω) x (hD ω) hx hxD (fun j => b j ω) q
    (T ω) V hV hcell p hp.le
  rw [he] at h
  simpa only [q,v,sum_dotProduct] using h

theorem dyadic_maximum_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : (k : ℕ) → Fin (2^k) → Ω → ℝ) (hX : ∀ k i, Measurable (X k i)) (k : ℕ) :
    Measurable (dyadicMaximum X k) := by
  have he : dyadicMaximum X k = Finset.univ.sup' (dyadic_candidates_nonempty k) (X k) := by
    funext ω
    rw [Finset.sup'_apply]
    rfl
  rw [he]
  exact Finset.measurable_sup' _ (fun i _ => hX k i)

theorem dyadic_series_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : (k : ℕ) → Fin (2^k) → Ω → ℝ) (hX : ∀ k i, Measurable (X k i)) (p : ℝ) :
    Measurable (fun ω => ⨆ N : ℕ, ENNReal.ofReal ((∑ k ∈ Finset.range N, dyadicMaximum X k ω) ^ p)) := by
  apply Measurable.iSup
  intro N
  exact ((Finset.measurable_sum _ (fun k _ => dyadic_maximum_measurable X hX k)).pow_const p).ennreal_ofReal

theorem cross_increment_from_induction (ambient d : ℕ) (hd : d < ambient)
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
      (_ : Measurable[F 0] D) (_ : ∀ ω, 0 ≤ D ω)
      (_ : ∀ ω, energyPrefix (fun j => b j ω) (T ω) ≤ D ω),
      positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal (crossIncrementMaximum M B T ω ^ p)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (C * D ω ^ (p/2)) := by
  obtain ⟨CX,hCX,hcells⟩ := dyadic_cells_from_induction ambient d hd K c p C₂ Cₛ
    hK hc hc1 hp hC₂ hCₛ ih
  let Q := (1-(2 : ℝ)^(1/p-1/2))^(-p)
  refine ⟨CX*Q,mul_nonneg hCX (Real.rpow_nonneg (sub_pos.mpr (dyadic_ratio_properties p hp).2).le _),?_⟩
  intro Ω mΩ μ inst F M b hbm hb B hBm δ hblock hδ T hT D hDm hD hbudget
  have hDa := hDm.mono (F.le 0) le_rfl
  have hTa := hT.mono (F.le 0) le_rfl
  have hba (j : ℕ) := (hbm j).mono (F.le 0) le_rfl
  let X := dyadicCellMaximum M b B T D
  have hXm := dyadic_cell_measurable M b B T D hba hBm hTa hDa
  have hX0 := dyadic_cell_nonnegative M b B T D
  have h := dyadic_candidate_series (F 0) μ (F.le 0) X hXm hX0 p hp
    (fun ω => ENNReal.ofReal (CX*D ω^(p/2)))
    ((measurable_const.mul (hDm.pow_const (p/2))).ennreal_ofReal)
    (fun k j => @hcells Ω mΩ μ inst F M b hbm hb B hBm δ hblock hδ T hT D hDm hD k j)
  have hB0 (j : ℕ) (ω : Ω) (hj : b j ω = 0) : B j ω = 0 :=
    zero_comparison_cross _ _ (δ j ω) (b j ω) K (hblock j ω) hj (hδ j ω)
  have hmon := positive_moment_mono (F 0) μ (F.le 0) _ _
    ((cross_increment_measurable M B T hBm hTa).pow_const p).ennreal_ofReal
    (dyadic_series_measurable X hXm p)
    (ae_of_all μ (cross_increment_pointwise M b B T D hb hB0 hD hbudget (by linarith)))
  filter_upwards [hmon,h] with ω hmon h
  have he : ENNReal.ofReal (CX*D ω^(p/2)) * ENNReal.ofReal Q = ENNReal.ofReal ((CX*Q)*D ω^(p/2)) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hCX (Real.rpow_nonneg (hD ω) _))]
    congr 1
    ring
  exact (hmon.trans h).trans_eq he

end Paper002.Moment
