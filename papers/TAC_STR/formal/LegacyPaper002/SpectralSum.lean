import LegacyPaper002.WindowBound
import LegacyPaper002.Normalization

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment
universe u

theorem positive_moment_tsum {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ) (X : ℕ → Ω → ℝ≥0∞)
    (hX : ∀ n, Measurable (X n)) :
    positiveConditionalMoment m μ (fun ω => ∑' n, X n ω) =ᵐ[μ]
      fun ω => ∑' n, positiveConditionalMoment m μ (X n) ω := by
  apply positive_moment_unique m μ hm _ _ (Measurable.ennreal_tsum hX)
    (Measurable.ennreal_tsum (fun n => positive_moment_measurable m μ (X n)))
  intro S hS
  rw [lintegral_tsum (fun n => ((positive_moment_measurable m μ (X n)).mono hm le_rfl).aemeasurable),
    lintegral_tsum (fun n => (hX n).aemeasurable)]
  exact tsum_congr (fun n => positive_moment_set_integral m μ hm (X n) (hX n) S hS)

theorem spectral_scale (p L : ℝ) (hL : 0 < L) (k : ℕ) :
    ((2:ℝ)^k*L)^(-p/2)=((2:ℝ)^(-p/2))^k*L^(-p/2) := by
  rw [Real.mul_rpow (pow_nonneg (by norm_num) k) hL.le,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  congr 2
  ring

theorem spectral_geometric_sum (C p L : ℝ) (hC : 0 ≤ C) (hp : 0 < p) (hL : 0 < L) :
    (∑' k : ℕ, ENNReal.ofReal (C*((2:ℝ)^k*L)^(-p/2))) =
      ENNReal.ofReal ((C*(1-(2:ℝ)^(-p/2))⁻¹)*L^(-p/2)) := by
  let r := (2:ℝ)^(-p/2)
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs : Summable (fun k : ℕ => C*(r^k*L^(-p/2))) :=
    ((summable_geometric_of_lt_one hr hr1).mul_right (L^(-p/2))).mul_left C
  simp_rw [spectral_scale p L hL]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs,
    tsum_mul_left,tsum_mul_right,tsum_geometric_of_lt_one hr hr1]
  congr 1
  ring

namespace InverseMomentModel
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Filtration ℕ mΩ} {d : ℕ} {K c p C₂ Cₛ : ℝ}

noncomputable def euclideanFinite (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (T : Ω → ℕ) (ω : Ω) : ℝ≥0∞ := by
  classical
  exact ⨆ t : ℕ, if t ≤ T ω then ENNReal.ofReal (‖WithLp.toLp 2 ((M.information t ω)⁻¹*ᵥM.score t ω)‖^p) else 0

noncomputable def euclideanMaximum (M : InverseMomentModel μ F d K c p C₂ Cₛ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t : ℕ, ENNReal.ofReal (‖WithLp.toLp 2 ((M.information t ω)⁻¹*ᵥM.score t ω)‖^p)

theorem euclidean_finite_measurable (M : InverseMomentModel μ F d K c p C₂ Cₛ)
    (T : Ω → ℕ) (hT : Measurable T) : Measurable (M.euclideanFinite T) := by
  classical
  apply Measurable.iSup
  intro t
  exact (((euclidean_norm_measurable _ (M.inverse_score_measurable t)).pow_const p).ennreal_ofReal).ite
    (measurableSet_le measurable_const hT) measurable_const

theorem euclidean_maximum_measurable (M : InverseMomentModel μ F d K c p C₂ Cₛ) :
    Measurable M.euclideanMaximum := Measurable.iSup (fun t =>
      ((euclidean_norm_measurable _ (M.inverse_score_measurable t)).pow_const p).ennreal_ofReal)

end InverseMomentModel

theorem euclidean_from_dimension_induction (d : ℕ) (K c p C₂ Cₛ : ℝ)
    (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1) (hp : 2 < p) (hC₂ : 0 ≤ C₂) (hCₛ : 0 ≤ Cₛ)
    (ih : InverseMomentBelow.{u} (d+1) p C₂ Cₛ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
      (M : InverseMomentModel μ F (d+1) K c p C₂ Cₛ) (L : ℝ) (_ : 0 < L)
      (_ : ∀ ω, quadraticLower L (M.prior ω)),
      positiveConditionalMoment (F 0) μ M.euclideanMaximum ≤ᵐ[μ]
        fun _ => ENNReal.ofReal (C*L^(-p/2)) := by
  classical
  obtain ⟨CW,hCW,hwin⟩ := spectral_window_inverse_moment d K c p C₂ Cₛ hK hc hc1 hp hC₂ hCₛ ih
  let r := (2:ℝ)^(-p/2)
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨CW*(1-r)⁻¹,mul_nonneg hCW (inv_nonneg.mpr (sub_pos.mpr hr1).le),?_⟩
  intro Ω mΩ μ inst F M L hL hlower
  have hfinite (T : Ω → ℕ) (hT : Measurable[F 0] T) :
      positiveConditionalMoment (F 0) μ (M.euclideanFinite T) ≤ᵐ[μ]
        fun _ => ENNReal.ofReal ((CW*(1-r)⁻¹)*L^(-p/2)) := by
    have hpoint (ω : Ω) : M.euclideanFinite T ω ≤ ∑' k : ℕ, M.windowMaximum L k T ω := by
      apply iSup_le
      intro t
      split_ifs with ht
      · have hat : quadraticLower L (M.referenceInformation t ω) := by
          apply quadratic_lower_monotone (M.prior ω) _ L (hlower ω)
          simpa only [InverseMomentModel.referenceInformation,informationPrefix,Finset.range_zero,Finset.sum_empty,add_zero] using M.reference_information_monotone 0 t (Nat.zero_le t) ω
        obtain ⟨k,hk⟩ := spectral_bin_cover (Fin.last d) _ L hL hat
        have hle : ENNReal.ofReal (‖WithLp.toLp 2 ((M.information t ω)⁻¹*ᵥM.score t ω)‖^p) ≤ M.windowMaximum L k T ω := by
          have hh := le_iSup (fun s : ℕ => if s ≤ T ω ∧ M.spectralWindow L k s ω then
            ENNReal.ofReal (‖WithLp.toLp 2 ((M.information s ω)⁻¹*ᵥM.score s ω)‖^p) else 0) t
          simpa only [if_pos (show t ≤ T ω ∧ M.spectralWindow L k t ω from ⟨ht,hk⟩)] using hh
        exact hle.trans (ENNReal.le_tsum k)
      · exact bot_le
    have hm := positive_moment_mono (F 0) μ (F.le 0) _ _
      (M.euclidean_finite_measurable T (hT.mono (F.le 0) le_rfl))
      (Measurable.ennreal_tsum (fun k => M.window_maximum_measurable L k T hT)) (ae_of_all μ hpoint)
    have hs := positive_moment_tsum (F 0) μ (F.le 0) _ (fun k => M.window_maximum_measurable L k T hT)
    have hb (k : ℕ) := @hwin Ω mΩ μ inst F M T hT L hL k
    filter_upwards [hm,hs,ae_all_iff.mpr hb] with ω hm hs hb
    rw [hs] at hm
    have hh := hm.trans (ENNReal.tsum_le_tsum hb)
    rw [spectral_geometric_sum CW p L hCW (by linarith) hL] at hh
    exact hh
  have hmono : Monotone (fun n : ℕ => M.euclideanFinite (fun _ => n)) := by
    intro n m hnm ω
    apply iSup_le
    intro t
    split_ifs with ht
    · exact le_iSup_of_le t (by rw [if_pos (ht.trans hnm)])
    · exact bot_le
  have hsup : (fun ω => ⨆ n : ℕ, M.euclideanFinite (fun _ => n) ω)=M.euclideanMaximum := by
    funext ω
    apply le_antisymm
    · apply iSup_le
      intro n
      apply iSup_le
      intro t
      split_ifs
      · exact le_iSup (fun t : ℕ => ENNReal.ofReal (‖WithLp.toLp 2 ((M.information t ω)⁻¹*ᵥM.score t ω)‖^p)) t
      · exact bot_le
    · apply iSup_le
      intro t
      apply le_iSup_of_le t
      apply le_iSup_of_le t
      simp only [le_refl,if_true,le_refl]
  have hh := positive_moment_iSup_le (F 0) μ (F.le 0) _
    (fun n => M.euclidean_finite_measurable (fun _ => n) measurable_const) hmono
    _ measurable_const (fun n => hfinite (fun _ => n) measurable_const)
  rw [hsup] at hh
  exact hh

end Paper002.Moment
