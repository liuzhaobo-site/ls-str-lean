import Paper.StableCrossMax
set_option autoImplicit false
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

theorem coordinate_l1_square_le_impulse_l2_square {b : ℕ} (h : ℕ→GramCov.RLS.Vec b)
    (hs : Summable (fun a=>‖WithLp.toLp 2 (h a)‖)) :
    (∑r : Fin b,(∑'a : ℕ,|h a r|)^2)≤(∑'a : ℕ,‖WithLp.toLp 2 (h a)‖)^2 := by
  let g:=fun a : ℕ=>WithLp.toLp 2 (fun r : Fin b=>|h a r|)
  have hnorm (a : ℕ) : ‖g a‖=‖WithLp.toLp 2 (h a)‖ := by
    have he : ‖g a‖^2=‖WithLp.toLp 2 (h a)‖^2 := by
      simp only [g,EuclideanSpace.norm_sq_eq,PiLp.toLp_apply,Real.norm_eq_abs,abs_abs,sq_abs]
    nlinarith [norm_nonneg (g a),norm_nonneg (WithLp.toLp 2 (h a))]
  have hg : Summable g := by
    apply Summable.of_norm
    simpa only [hnorm] using hs
  have hc (r : Fin b) : (∑'a : ℕ,g a) r=∑'a : ℕ,|h a r| := by
    have he:=(PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin b=>ℝ) r).map_tsum hg
    simpa only [g,PiLp.proj_apply,PiLp.toLp_apply] using he
  have hbound : ‖∑'a : ℕ,g a‖≤∑'a : ℕ,‖WithLp.toLp 2 (h a)‖ := by
    have hgnorm : Summable (fun a=>‖g a‖) := by simpa only [hnorm] using hs
    simpa only [hnorm] using norm_tsum_le_tsum_norm hgnorm
  have he : ‖∑'a : ℕ,g a‖^2=∑r : Fin b,(∑'a : ℕ,|h a r|)^2 := by
    simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,hc]
  rw [←he]
  exact pow_le_pow_left₀ (norm_nonneg _) hbound 2

end GramCov.StableEstimates
