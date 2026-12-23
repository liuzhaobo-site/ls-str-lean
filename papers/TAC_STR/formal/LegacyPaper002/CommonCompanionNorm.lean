import LegacyPaper002.CompanionStability

set_option autoImplicit false
open Matrix Polynomial
open scoped Topology
namespace Paper002.Moment

theorem companion_row_distance_continuous {q : ℕ} (b : Vec (q+1)) (hb : b 0 ≠ 0) :
    ContinuousAt (fun v : EuclideanSpace ℝ (Fin (q+1)) => companionRowDistance b (WithLp.ofLp v))
      (WithLp.toLp 2 b) := by
  have hp (i : Fin (q+1)) : ContinuousAt (fun v : EuclideanSpace ℝ (Fin (q+1)) => WithLp.ofLp v i)
      (WithLp.toLp 2 b) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (q+1) => ℝ) i).continuous.continuousAt
  unfold companionRowDistance
  apply tendsto_finset_sum
  intro i hi
  exact (((hp 0).inv₀ hb).mul (hp i.succ)).sub_const ((b 0)⁻¹*b i.succ) |>.abs

theorem fir_common_companion_norm {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0) :
    ∃ δ C κ : ℝ, 0 < δ ∧ 1 < C ∧ 0 < κ ∧ κ < 1 ∧
      (∀ x : Vec (q+1), ‖WithLp.toLp 2 x‖ ≤ companionNorm b hB x) ∧
      (∀ x : Vec (q+1), companionNorm b hB x ≤ C*coordinateAbs x) ∧
      ∀ θ : Vec (q+1), ‖WithLp.toLp 2 (θ-b)‖ ≤ δ → θ 0 ≠ 0 ∧
        ∀ x : Vec (q+1), companionNorm b hB (inputCompanion θ x) ≤ κ*companionNorm b hB x := by
  obtain ⟨C,κ,hC,hκ,hκ1,hlow,hup,hcon⟩ := companion_strict_norm b hB
  have hC0 : 0 < C := by linarith
  have hb : b 0 ≠ 0 := by
    have hz := hB 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero] using hz
  have heps : 0 < (1-κ)/(2*C) := div_pos (sub_pos.mpr hκ1) (mul_pos (by norm_num) hC0)
  obtain ⟨ε,hε,hclose⟩ := Metric.continuousAt_iff.mp (companion_row_distance_continuous b hb) _ heps
  obtain ⟨δ₀,U,τ,hd₀,hU,hτ,hτ1,hu⟩ := fir_uniform_inverse_exponential b hB
  refine ⟨min (ε/2) δ₀,C,(1+κ)/2,lt_min (half_pos hε) hd₀,hC,by linarith,by linarith,hlow,hup,?_⟩
  intro θ hθ
  have hθ0 : θ 0 ≠ 0 := by
    simpa only [Polynomial.constantCoeff_coe,Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ q)] using
      (hu θ (hθ.trans (min_le_right _ _))).1
  refine ⟨hθ0,?_⟩
  have hdist : dist (WithLp.toLp 2 θ) (WithLp.toLp 2 b) < ε := by
    rw [dist_eq_norm,←WithLp.toLp_sub]
    exact (hθ.trans (min_le_left _ _)).trans_lt (by linarith)
  have hd : companionRowDistance b θ ≤ (1-κ)/(2*C) := by
    have hh := (hclose hdist).le
    simpa only [WithLp.ofLp_toLp,companionRowDistance,sub_self,abs_zero,Finset.sum_const_zero,
      dist_eq_norm,sub_zero,Real.norm_eq_abs,Finset.abs_sum_of_nonneg (fun i _ => abs_nonneg _)] using hh
  intro x
  have hx0 : 0 ≤ coordinateAbs x := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hn0 : 0 ≤ companionNorm b hB x := apply_nonneg _ _
  have hd0 : 0 ≤ companionRowDistance b θ := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have he : inputCompanion θ x=inputCompanion b x+(inputCompanion θ x-inputCompanion b x) := by abel
  calc
    _ ≤ companionNorm b hB (inputCompanion b x)+companionNorm b hB (inputCompanion θ x-inputCompanion b x) := by
      conv_lhs => rw [he]
      exact map_add_le_add (companionNorm b hB) _ _
    _ ≤ κ*companionNorm b hB x+C*(companionRowDistance b θ*coordinateAbs x) :=
      add_le_add (hcon x) ((hup _).trans (mul_le_mul_of_nonneg_left (companion_difference_coordinate_bound b θ x) hC0.le))
    _ ≤ κ*companionNorm b hB x+C*(((1-κ)/(2*C))*companionNorm b hB x) := by
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ hC0.le
      exact (mul_le_mul_of_nonneg_left (companion_norm_lower b hB x) hd0).trans
        (mul_le_mul_of_nonneg_right hd hn0)
    _ = _ := by field_simp;ring

end Paper002.Moment
