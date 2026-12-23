import LegacyPaper002.SpectralWindows
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment
universe u

theorem prior_cross_energy {m d : ℕ} (A : Mat m) (hA : A.PosDef) (e : Fin d ↪ Fin m) (j : Fin m) :
    (fun i => A (e i) j) ⬝ᵥ ((A.submatrix e e)⁻¹*ᵥ(fun i => A (e i) j)) ≤ A j j := by
  apply schur_cross_bound _ _ _ (principal_positive_definite e A hA)
  rw [bordered_submatrix _ hA.1]
  exact hA.posSemidef.submatrix _

namespace InverseMomentModel
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}

theorem reference_diagonal_prefix (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (j : Fin d) (R : ℕ) (ω : Ω) : M.referenceInformation R ω j j =
      M.prior ω j j+∑ n ∈ Finset.range R, M.known n ω j j := by
  simp only [referenceInformation,informationPrefix,Matrix.add_apply,Matrix.sum_apply]

theorem diagonal_actual_budget (M : InverseMomentModel μ F d K c p C₂ Cₛ) (hK : 0 ≤ K)
    (j : Fin d) (R : ℕ) (ω : Ω) :
    (∑ n ∈ Finset.range R, M.actual n ω j j) ≤ K*M.referenceInformation R ω j j := by
  have h := Finset.sum_le_sum (fun n (_ : n ∈ Finset.range R) => dominated_diagonal _ _ K (M.dominated n ω) j)
  rw [← Finset.mul_sum] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hK
  rw [reference_diagonal_prefix]
  exact le_add_of_nonneg_left (positive_diagonal _ (M.prior_positive ω).posSemidef j)

theorem diagonal_known_budget (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (j : Fin d) (R : ℕ) (ω : Ω) :
    energyPrefix (fun n => M.known n ω j j) R ≤ M.referenceInformation R ω j j := by
  rw [reference_diagonal_prefix]
  exact le_add_of_nonneg_left (positive_diagonal _ (M.prior_positive ω).posSemidef j)

theorem initial_cross_reference_budget (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    {l : ℕ} (e : Fin l ↪ Fin d) (j : Fin d) (R : ℕ) (ω : Ω) :
    (fun i => M.prior ω (e i) j) ⬝ᵥ (((M.prior ω).submatrix e e)⁻¹*ᵥ(fun i => M.prior ω (e i) j)) ≤
      M.referenceInformation R ω j j := by
  apply (prior_cross_energy _ (M.prior_positive ω) e j).trans
  rw [reference_diagonal_prefix]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun n _ => positive_diagonal _ (M.known_positive n ω) j))

theorem scalar_known_reference_maximum (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (j : Fin d) (hK : 0 ≤ K) (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (R : Ω → ℕ) (hR : Measurable[F 0] R) :
    positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal
      (finiteTailMaximum (fun t ω => |M.score t ω j|) (fun _ => 0) R ω ^ p)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal (maximalConstant p C₂ Cₛ*(K*M.referenceInformation (R ω) ω j j)^(p/2)) := by
  have hstop : IsStoppingTime F R := fun n => F.mono (Nat.zero_le n) _ (measurableSet_le hR measurable_const)
  have hD : Measurable[F 0] (fun ω => K*M.referenceInformation (R ω) ω j j) :=
    measurable_const.mul ((measurable_pi_apply j).comp ((measurable_pi_apply j).comp
      (measurable_natural_selection (mΩ := F 0) M.referenceInformation M.reference_information_measurable R hR)))
  have hbm (n : ℕ) : Measurable[F n] (fun ω => M.actual n ω j j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply j).comp (M.actual_measurable n))
  have hs (n : ℕ) := M.second n (fun _ => Pi.single j 1) measurable_const
  have hh (n : ℕ) := M.high n (fun _ => Pi.single j 1) measurable_const
  have h := known_horizon_scalar_maximal (coordinate_martingale M.martingale j)
    (fun ω => by simp only [M.zero ω,Pi.zero_apply]) R hstop
    (fun ω => K*M.referenceInformation (R ω) ω j j) hD
    (fun n ω => M.actual n ω j j) hbm
    (fun n ω => positive_diagonal _ (M.actual_positive n ω) j)
    (fun ω => M.diagonal_actual_budget hK j (R ω) ω) p C₂ Cₛ hp hC₂ hCₛ
    (fun n => by simpa [Matrix.mulVec,dotProduct,Pi.single_apply,increment] using hs n)
    (fun n => by simpa [Matrix.mulVec,dotProduct,Pi.single_apply,increment] using hh n)
  simpa only [finiteTailMaximum,Doob.runMax,if_pos (Nat.zero_le _)] using h

end InverseMomentModel
theorem positive_moment_local_bound {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable X) (S : Set Ω) (hS : MeasurableSet[m] S)
    (D : Ω → ℝ) (hD : ∀ ω, 0 ≤ D ω) (C A q : ℝ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hDA : ∀ ω ∈ S, D ω ≤ A)
    (hbound : positiveConditionalMoment m μ X ≤ᵐ[μ] fun ω => ENNReal.ofReal (C*D ω^q)) :
    positiveConditionalMoment m μ (S.indicator X) ≤ᵐ[μ] fun _ => ENNReal.ofReal (C*A^q) := by
  classical
  let W := fun ω => if ω ∈ S then (1 : ℝ≥0∞) else 0
  have hW : Measurable[m] W := measurable_const.ite hS measurable_const
  have he : (fun ω => W ω*X ω) = S.indicator X := by funext ω;by_cases hω : ω ∈ S <;> simp [W,hω]
  have hpull := positive_moment_pullout (mΩ := mΩ) m μ hm X W hX hW
  rw [he] at hpull
  filter_upwards [hpull,hbound] with ω hpull hb
  rw [hpull]
  by_cases hω : ω ∈ S
  · simp only [W,if_pos hω,one_mul]
    exact hb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hD ω) (hDA ω hω) hq) hC))
  · simp only [W,if_neg hω,zero_mul]
    exact bot_le

/-- Apply actual D.9 with the reference diagonal as its derived known budget. -/
theorem known_reference_cross_from_induction (ambient l : ℕ) (hl : l < ambient)
    (K c p C₂ Cₛ : ℝ) (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (ih : InverseMomentBelow.{u} ambient p C₂ Cₛ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (M : InverseMomentModel μ F ambient K c p C₂ Cₛ)
      (e : Fin l ↪ Fin ambient) (j : Fin ambient)
      (R : Ω → ℕ) (_ : Measurable[F 0] R),
      positiveConditionalMoment (F 0) μ (fun ω => ENNReal.ofReal
        (finiteTailMaximum (fun t ω => |(fun i => M.information t ω (e i) j) ⬝ᵥ
          (((M.information t ω).submatrix e e)⁻¹ *ᵥ (fun i => M.score t ω (e i)))|)
          (fun _ => 0) R ω ^ p)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (C*M.referenceInformation (R ω) ω j j^(p/2)) := by
  obtain ⟨C,hC,hbound⟩ := cross_block_principal_maximal ambient l hl K c p C₂ Cₛ
    hK hc hc1 hp hC₂ hCₛ ih
  refine ⟨C,hC,?_⟩
  intro Ω mΩ μ inst F M e j R hR
  have hDm : Measurable[F 0] (fun ω => M.referenceInformation (R ω) ω j j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply j).comp
      (measurable_natural_selection (mΩ := F 0) M.referenceInformation M.reference_information_measurable R hR))
  exact @hbound Ω mΩ μ inst F M e j R hR _ hDm
    (fun ω => M.diagonal_known_budget j (R ω) ω)
    (fun ω => M.initial_cross_reference_budget e j (R ω) ω)

theorem principal_cross_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {m d : ℕ} {K c p C₂ Cₛ : ℝ}
    (M : InverseMomentModel μ F m K c p C₂ Cₛ) (e : Fin d ↪ Fin m) (j : Fin m) (t : ℕ) :
    Measurable (fun ω => |(fun i => M.information t ω (e i) j) ⬝ᵥ
      (((M.information t ω).submatrix e e)⁻¹*ᵥ(fun i => M.score t ω (e i)))|) := by
  have ha : Measurable (fun ω i => M.information t ω (e i) j) := by
    apply measurable_pi_lambda
    intro i
    exact (measurable_pi_apply j).comp ((measurable_pi_apply (e i)).comp (M.information_measurable t))
  have h := (M.principal e).pairing_measurable _ ha (fun _ => t) measurable_const
  simpa only [InverseMomentModel.principal_information] using h

/-- The two actual numerator moments on an initial event with a controlled reference diagonal. -/
theorem last_block_numerator_event_moments (ambient l : ℕ) (hl : l < ambient)
    (K c p C₂ Cₛ : ℝ) (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (ih : InverseMomentBelow.{u} ambient p C₂ Cₛ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (M : InverseMomentModel μ F ambient K c p C₂ Cₛ)
      (e : Fin l ↪ Fin ambient) (j : Fin ambient)
      (R : Ω → ℕ) (_ : Measurable[F 0] R) (S : Set Ω) (_ : MeasurableSet[F 0] S)
      (L : ℝ) (_ : 0 < L) (_ : ∀ ω ∈ S, M.referenceInformation (R ω) ω j j ≤ 2*L),
      (positiveConditionalMoment (F 0) μ (S.indicator (fun ω => ENNReal.ofReal
        (finiteTailMaximum (fun t ω => |(fun i => M.information t ω (e i) j) ⬝ᵥ
          (((M.information t ω).submatrix e e)⁻¹ *ᵥ (fun i => M.score t ω (e i)))|)
          (fun _ => 0) R ω ^ p))) ≤ᵐ[μ] fun _ => ENNReal.ofReal (C*L^(p/2))) ∧
      (positiveConditionalMoment (F 0) μ (S.indicator (fun ω => ENNReal.ofReal
        (finiteTailMaximum (fun t ω => |M.score t ω j|) (fun _ => 0) R ω ^ p))) ≤ᵐ[μ]
          fun _ => ENNReal.ofReal (C*L^(p/2))) := by
  obtain ⟨CX,hCX,hcross⟩ := known_reference_cross_from_induction ambient l hl K c p C₂ Cₛ
    hK hc hc1 hp hC₂ hCₛ ih
  let CS := max (maximalConstant p C₂ Cₛ*K^(p/2)) 0
  have hCS : 0 ≤ CS := le_max_right _ _
  have hK0 : 0 ≤ K := le_trans (by norm_num) hK
  refine ⟨(CX+CS)*(2 : ℝ)^(p/2),mul_nonneg (add_nonneg hCX hCS) (Real.rpow_nonneg (by norm_num) _),?_⟩
  intro Ω mΩ μ inst F M e j R hR S hS L hL hdiag
  let D := fun ω => M.referenceInformation (R ω) ω j j
  have hD (ω : Ω) : 0 ≤ D ω := positive_diagonal _ (M.reference_information_positive (R ω) ω).posSemidef j
  have hRa : Measurable R := hR.mono (F.le 0) le_rfl
  let X := fun ω => ENNReal.ofReal (finiteTailMaximum (fun t ω => |(fun i => M.information t ω (e i) j) ⬝ᵥ
    (((M.information t ω).submatrix e e)⁻¹*ᵥ(fun i => M.score t ω (e i)))|) (fun _ => 0) R ω^p)
  let Y := fun ω => ENNReal.ofReal (finiteTailMaximum (fun t ω => |M.score t ω j|) (fun _ => 0) R ω^p)
  have hXm : Measurable X := ((finite_tail_measurable _ (principal_cross_measurable M e j) _ R measurable_const hRa).pow_const p).ennreal_ofReal
  have hYm : Measurable Y := ((finite_tail_measurable _ (fun t => continuous_abs.measurable.comp
    ((measurable_pi_apply j).comp ((M.martingale.stronglyMeasurable t).measurable.mono (F.le t) le_rfl)))
    _ R measurable_const hRa).pow_const p).ennreal_ofReal
  have hx := @hcross Ω mΩ μ inst F M e j R hR
  have hy : positiveConditionalMoment (F 0) μ Y ≤ᵐ[μ] fun ω => ENNReal.ofReal (CS*D ω^(p/2)) := by
    have h := M.scalar_known_reference_maximum j hK0 hp hC₂ hCₛ R hR
    filter_upwards [h] with ω hω
    have he : maximalConstant p C₂ Cₛ*(K*D ω)^(p/2) =
        (maximalConstant p C₂ Cₛ*K^(p/2))*D ω^(p/2) := by rw [Real.mul_rpow hK0 (hD ω)];ring
    apply hω.trans
    apply ENNReal.ofReal_le_ofReal
    rw [he]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hD ω) _)
  have hxS := positive_moment_local_bound (F 0) μ (F.le 0) X hXm S hS D hD CX (2*L) (p/2) hCX
    (by linarith) hdiag hx
  have hyS := positive_moment_local_bound (F 0) μ (F.le 0) Y hYm S hS D hD CS (2*L) (p/2) hCS
    (by linarith) hdiag hy
  have hscale (C : ℝ) (hCC : C ≤ CX+CS) :
      ENNReal.ofReal (C*(2*L)^(p/2)) ≤ ENNReal.ofReal (((CX+CS)*(2 : ℝ)^(p/2))*L^(p/2)) := by
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hL.le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg hL.le _)
  exact ⟨hxS.trans (ae_of_all μ (fun _ => hscale CX (le_add_of_nonneg_right hCS))),
    hyS.trans (ae_of_all μ (fun _ => hscale CS (le_add_of_nonneg_left hCX)))⟩

end Paper002.Moment
