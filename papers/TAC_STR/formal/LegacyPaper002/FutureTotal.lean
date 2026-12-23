import LegacyPaper002.SpectralNumerators

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment
universe u

theorem sqrt_inverse_rows {d : ℕ} (A : Mat d) (hA : A.PosDef) (i : Fin d) :
    (fun j => CFC.sqrt A i j) ⬝ᵥ (A⁻¹*ᵥ(fun j => CFC.sqrt A i j)) = 1 := by
  have h := inverse_sqrt_rows A⁻¹ hA.inv i
  simpa only [inverseSqrt,Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')] using h

/-- Actual total future principal inverse process, with its past score retained. -/
theorem total_future_from_dimension_induction (ambient d : ℕ) (hd : d < ambient)
    (K c p C₂ Cₛ : ℝ) (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (ih : InverseMomentBelow.{u} ambient p C₂ Cₛ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (M : InverseMomentModel μ F d K c p C₂ Cₛ)
      (τ : Ω → ℕ) (_ : Measurable[F 0] τ),
      positiveConditionalMoment (F 0) μ (fun ω => ⨆ n : ℕ, ENNReal.ofReal
        (‖WithLp.toLp 2 (CFC.sqrt (M.information (τ ω) ω)*ᵥ
          ((M.information (τ ω+n) ω)⁻¹*ᵥM.score (τ ω+n) ω))‖^p)) ≤ᵐ[μ] fun _ => ENNReal.ofReal C := by
  obtain ⟨CX,hCX,hcross⟩ := cross_from_dimension_induction ambient d hd K c p C₂ Cₛ
    hK hc hc1 hp hC₂ hCₛ ih
  let fct := (d : ℝ)^(p/2-1)
  have hfct : 0 ≤ fct := Real.rpow_nonneg (Nat.cast_nonneg d) _
  refine ⟨(fct*d)*CX,mul_nonneg (mul_nonneg hfct (Nat.cast_nonneg d)) hCX,?_⟩
  intro Ω mΩ μ inst F M τ hτ
  have hτa := hτ.mono (F.le 0) le_rfl
  let E := fun ω => M.information (τ ω) ω
  let B := fun ω => CFC.sqrt (E ω)
  have hEm : Measurable E := M.selected_information_measurable τ hτa
  have hBm : Measurable B := matrix_sqrt_measurable E hEm (fun ω => (M.information_positive (τ ω) ω).posSemidef)
  let f := fun n ω => B ω*ᵥ((M.information (τ ω+n) ω)⁻¹*ᵥM.score (τ ω+n) ω)
  let X := fun (i : Fin d) ω => ⨆ n : ℕ, ENNReal.ofReal (|f n ω i|^p)
  have hrow (i : Fin d) : Measurable (fun ω j => B ω i j) := (measurable_pi_apply i).comp hBm
  have hXi (i : Fin d) : Measurable (X i) := Measurable.iSup (fun n =>
    (M.pairing_measurable (fun ω => B ω i) (hrow i) (fun ω => τ ω+n) (hτa.add measurable_const)).pow_const p |>.ennreal_ofReal)
  have hfm (n : ℕ) : Measurable (f n) := measurable_matrix_mulVec d B _ hBm
    (measurable_matrix_mulVec d _ _ ((measurable_matrix_inverse d).comp
      (M.selected_information_measurable _ (hτa.add measurable_const)))
      (M.selected_score_measurable _ (hτa.add measurable_const)))
  have hZ : Measurable (fun ω => ⨆ n : ℕ, ENNReal.ofReal (‖WithLp.toLp 2 (f n ω)‖^p)) :=
    Measurable.iSup (fun n => ((euclidean_norm_measurable _ (hfm n)).pow_const p).ennreal_ofReal)
  have hbound (i : Fin d) : positiveConditionalMoment (F 0) μ (X i) ≤ᵐ[μ] fun _ => ENNReal.ofReal CX := by
    have h := @hcross Ω mΩ μ inst F M τ hτ (fun ω => B ω i) (hrow i) (fun _ => 1) measurable_const
      (fun ω => (sqrt_inverse_rows _ (M.information_positive (τ ω) ω) i).le)
    simpa only [Real.one_rpow,mul_one] using h
  have hpoint := ae_of_all μ (fun ω => vector_supremum_power_bound f p hp ω)
  have hmon := positive_moment_mono (F 0) μ (F.le 0) _ _ hZ
    (measurable_const.mul (Finset.measurable_sum _ (fun i _ => hXi i))) hpoint
  have hpull := positive_moment_pullout (F 0) μ (F.le 0) (fun ω => ∑ i : Fin d, X i ω)
    (fun _ => ENNReal.ofReal fct) (Finset.measurable_sum _ (fun i _ => hXi i)) measurable_const
  have hsum := positive_moment_finset_sum Finset.univ (F 0) μ (F.le 0) X hXi
  filter_upwards [hmon,hpull,hsum,ae_all_iff.mpr hbound] with ω hmon hpull hsum hbound
  rw [hpull,hsum] at hmon
  have hsumle := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hbound i)
  have h := hmon.trans (mul_le_mul_left' hsumle (ENNReal.ofReal fct))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have he : ENNReal.ofReal fct*((d : ℝ≥0∞)*ENNReal.ofReal CX) = ENNReal.ofReal ((fct*d)*CX) := by
    rw [← ENNReal.ofReal_natCast d,← ENNReal.ofReal_mul (Nat.cast_nonneg d),
      ← ENNReal.ofReal_mul hfct]
    congr 1
    ring
  exact h.trans_eq he

end Paper002.Moment
