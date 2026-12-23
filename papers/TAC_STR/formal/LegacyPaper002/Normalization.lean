import LegacyPaper002.NormalizeModel

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment
universe u

theorem inverse_sqrt_inverse {d : ℕ} (A : Mat d) (hA : A.PosDef) :
    (inverseSqrt A)⁻¹=CFC.sqrt A := by
  have hC := inverse_sqrt_positive A hA
  have he : (inverseSqrt A)⁻¹*(inverseSqrt A)⁻¹=A := by
    rw [← Matrix.mul_inv_rev,inverse_sqrt_square A hA,Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
  have h := CFC.sqrt_mul_self ((inverseSqrt A)⁻¹) hC.inv.posSemidef.nonneg
  rw [he] at h
  exact h.symm

theorem invertible_inverse_action {d : ℕ} (Q A : Mat d) (hQ : IsUnit Q)
    (hA : A.PosDef) (x : Vec d) :
    (Qᵀ*A*Q)⁻¹*ᵥ(Qᵀ*ᵥx) = Q⁻¹*ᵥ(A⁻¹*ᵥx) := by
  have hB := invertible_congruence_positive Q A hQ hA
  apply_fun (fun y => (Qᵀ*A*Q)*ᵥy) using (fun v w h => by
    have he := congrArg (fun z => (Qᵀ*A*Q)⁻¹*ᵥz) h
    simpa only [mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'),one_mulVec] using he)
  dsimp only
  rw [inverse_action _ _ hB]
  simp only [← mulVec_mulVec]
  have hcancel (y : Vec d) : Q*ᵥ(Q⁻¹*ᵥy)=y := by
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv Q (Matrix.isUnit_iff_isUnit_det Q |>.mp hQ),one_mulVec]
  rw [hcancel,inverse_action A x hA]

/-- Unbounded initial inverse square roots are handled on exhaustive initial events. -/
theorem normalized_of_unit_prior_bound (d : ℕ) (K c p C₂ Cₛ C : ℝ)
    (hE : ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (F : Filtration ℕ mΩ) (M : InverseMomentModel μ F d K c p C₂ Cₛ),
      (∀ ω (x : Vec d), coordinateSquare x ≤ x ⬝ᵥ(M.prior ω*ᵥx)) →
      positiveConditionalMoment (F 0) μ (fun ω => ⨆ t : ℕ,
        ENNReal.ofReal (‖WithLp.toLp 2 ((M.information t ω)⁻¹*ᵥM.score t ω)‖^p)) ≤ᵐ[μ] fun _ => ENNReal.ofReal C) :
    ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ],
      NormalizedInverseAssertion μ d K c p C₂ Cₛ C := by
  intro Ω mΩ μ inst F M
  let Q := fun ω => inverseSqrt (M.prior ω)
  have hQ : Measurable[F 0] Q := inverse_sqrt_measurable (mΩ := F 0) M.prior M.prior_measurable M.prior_positive
  have hQa := hQ.mono (F.le 0) le_rfl
  have hunit (ω : Ω) : IsUnit (Q ω) := (inverse_sqrt_positive _ (M.prior_positive ω)).isUnit
  have hQT (ω : Ω) : (Q ω)ᵀ=Q ω := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (inverse_sqrt_positive _ (M.prior_positive ω)).1
  have hZm : Measurable M.normalizedMaximum := by
    have hs := matrix_sqrt_measurable M.prior (M.prior_measurable.mono (F.le 0) le_rfl)
      (fun ω => (M.prior_positive ω).posSemidef)
    apply Measurable.iSup
    intro n
    exact ((euclidean_norm_measurable _ (measurable_matrix_mulVec d _ _ hs
      (measurable_matrix_mulVec d _ _ ((measurable_matrix_inverse d).comp (M.information_measurable n))
        ((M.martingale.stronglyMeasurable n).measurable.mono (F.le n) le_rfl)))).pow_const p).ennreal_ofReal
  let budget := fun ω => ∑ i : Fin d, ∑ j : Fin d, |Q ω i j|
  have hbudget : Measurable[F 0] budget := Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ =>
    continuous_abs.measurable.comp ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hQ))))
  have hk (k : ℕ) : ∀ᵐ ω ∂μ, budget ω ≤ (k:ℝ) →
      positiveConditionalMoment (F 0) μ M.normalizedMaximum ω ≤ ENNReal.ofReal C := by
    let S := {ω | budget ω ≤ (k:ℝ)}
    have hS : MeasurableSet[F 0] S := measurableSet_le hbudget measurable_const
    have hSa : MeasurableSet S := F.le 0 _ hS
    let B := M.restrictInitial S hS
    have hb (i j : Fin d) : ∃ b : ℝ, ∀ᵐ ω ∂μ.restrict S, ‖Q ω i j‖ ≤ b := by
      refine ⟨k,?_⟩
      filter_upwards [ae_restrict_mem hSa] with ω hω
      rw [Real.norm_eq_abs]
      have h1 : |Q ω i j| ≤ ∑ j : Fin d, |Q ω i j| := Finset.single_le_sum (fun l _ => abs_nonneg (Q ω i l)) (Finset.mem_univ j)
      have h2 : (∑ j : Fin d, |Q ω i j|) ≤ budget ω := Finset.single_le_sum (fun l _ => Finset.sum_nonneg (fun j _ => abs_nonneg (Q ω l j))) (Finset.mem_univ i)
      exact (h1.trans h2).trans hω
    let N := B.congruenceBounded Q hQ hunit hb
    have hprior (ω : Ω) : N.prior ω=1 := by
      change (Q ω)ᵀ*M.prior ω*Q ω=1
      rw [hQT]
      exact matrix_whitening _ (M.prior_positive ω)
    have hlow (ω : Ω) (x : Vec d) : coordinateSquare x ≤ x ⬝ᵥ(N.prior ω*ᵥx) := by
      rw [hprior,one_mulVec]
      simp only [coordinateSquare,dotProduct,pow_two,le_refl]
    have hh := @hE Ω mΩ (μ.restrict S) inferInstance F N hlow
    have heq : (fun ω => ⨆ t : ℕ, ENNReal.ofReal (‖WithLp.toLp 2 ((N.information t ω)⁻¹*ᵥN.score t ω)‖^p)) = M.normalizedMaximum := by
      funext ω
      apply iSup_congr
      intro t
      have he : N.information t ω=(Q ω)ᵀ*M.information t ω*Q ω := congruence_prefix _ _ _ t
      change ENNReal.ofReal (‖WithLp.toLp 2 ((N.information t ω)⁻¹*ᵥ((Q ω)ᵀ*ᵥM.score t ω))‖^p)=_
      rw [he,invertible_inverse_action _ _ (hunit ω) (M.information_positive t ω),inverse_sqrt_inverse _ (M.prior_positive ω)]
    rw [heq] at hh
    have hr := positive_moment_restrict (F 0) μ (F.le 0) M.normalizedMaximum hZm S hS
    have ht : ∀ᵐ ω ∂μ.restrict S, positiveConditionalMoment (F 0) μ M.normalizedMaximum ω ≤ ENNReal.ofReal C := by
      filter_upwards [hr,hh] with ω hr hh
      exact hr.symm.le.trans hh
    exact (ae_restrict_iff' hSa).mp ht
  filter_upwards [ae_all_iff.mpr hk] with ω hk
  obtain ⟨k,hk0⟩ := exists_nat_gt (budget ω)
  exact hk k hk0.le

end Paper002.Moment
