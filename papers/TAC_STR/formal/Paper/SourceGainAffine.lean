import Paper.SourcePredictability
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Real Matrix MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
namespace GramCov.Defined

noncomputable def sourceGainSlope (p q : ℕ) (s : Paper002.ClosedState p q) (r : ℝ) : ℝ:=
  ((s.1.2)⁻¹*ᵥPaper002.closedPhi p q s r) (Fin.natAdd p 0)/
    (1+Paper002.leverage s.1.2 (Paper002.closedPhi p q s r))

noncomputable def sourceGainOffset (p q : ℕ) (truth : Vec (p+(q+1)))
    (s : Paper002.ClosedState p q) (r : ℝ) : ℝ:=
  Paper002.closedGain p q s+sourceGainSlope p q s r*
    (Paper002.closedPhi p q s r ⬝ᵥtruth-Paper002.closedPhi p q s r ⬝ᵥs.1.1)

theorem source_gain_next_affine (p q : ℕ) (truth : Vec (p+(q+1)))
    (s : Paper002.ClosedState p q) (r w : ℝ) :
    Paper002.closedGain p q (Paper002.closedStep p q truth s r w)=
      sourceGainOffset p q truth s r+sourceGainSlope p q s r*w := by
  dsimp only [Paper002.closedGain,Paper002.closedStep,Paper002.update,sourceGainOffset,sourceGainSlope]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

theorem source_gain_affine_measurable {Ω : Type*} [MeasurableSpace Ω] (p q : ℕ)
    (truth : Vec (p+(q+1))) (s : Ω→Paper002.ClosedState p q) (r : Ω→ℝ)
    (hs : Measurable s) (hr : Measurable r) :
    Measurable (fun ω=>sourceGainOffset p q truth (s ω) (r ω)) ∧
      Measurable (fun ω=>sourceGainSlope p q (s ω) (r ω)) := by
  have hφ:=Paper002.measurable_closed_phi p q s r hs hr
  have hP:=(Paper002.measurable_matrix_inverse (p+(q+1))).comp hs.fst.snd
  have hPφ:=Paper002.measurable_matrix_mulVec (p+(q+1)) _ _ hP hφ
  have hB : Measurable (fun ω=>sourceGainSlope p q (s ω) (r ω)):=
    ((measurable_pi_apply (Fin.natAdd p 0)).comp hPφ).div
      (measurable_const.add (Paper002.measurable_dot_product _ _ _ hφ hPφ))
  exact ⟨((measurable_pi_apply (Fin.natAdd p 0)).comp hs.fst.fst).add
    (hB.mul ((Paper002.measurable_dot_product _ _ _ hφ measurable_const).sub
      (Paper002.measurable_dot_product _ _ _ hφ hs.fst.fst))),hB⟩

theorem source_gain_zero_slope_unchanged (p q : ℕ) (truth : Vec (p+(q+1)))
    (s : Paper002.ClosedState p q) (r : ℝ) (h : sourceGainSlope p q s r=0) :
    sourceGainOffset p q truth s r=Paper002.closedGain p q s := by
  rw [sourceGainOffset,h,zero_mul,add_zero]
end GramCov.Defined
