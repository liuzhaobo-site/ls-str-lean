import TAC.Physical11
namespace TAC
open Paper002 Paper002.Moment.BurstWindow Matrix Finset
set_option maxHeartbeats 2000000
-- main.tex 358–377. Cauchy in the prior or comparison metric.
theorem dual11 {d : ℕ} (A : Mat d) (ha : A.PosDef) (x y : Vec d) :
    (x ⬝ᵥ y)^2 ≤ energy A⁻¹ x * energy A y := by
  have h := inverse_quadratic_cauchy A x (A *ᵥ y) ha
  rw [show A⁻¹ *ᵥ (A *ᵥ y) = y by
    rw [mulVec_mulVec,nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (ne_of_gt ha.det_pos)),one_mulVec],
    dotProduct_comm (A *ᵥ y) y] at h
  exact h

-- main.tex 375–377. Join all three terms of the physical normal equation at any finite time.
theorem normal_score11 (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q) (hi : s.1.2.PosDef)
    (c r w : ℕ → ℝ) (L t : ℕ) (δ : ℝ) :
    let A := comparison9 p q θ s r L t
    let ℓ := clock9 L t
    let d := perturb11 p q θ c (closedResidual p q θ s r w)
    let z := clean11 p q θ s c r w
    let u := closedRun p q θ s r w t
    energy s.1.2 (s.1.1 - θ) ≤ δ^4*L/16 →
    energy A⁻¹ (∑ j ∈ range t, w j • z j) ≤ δ^4*ℓ/16 →
    ‖WithLp.toLp 2 (∑ j ∈ range t, w j • d j)‖ ≤ δ^2*ℓ/4 →
    energy A⁻¹ (u.1.2 *ᵥ (u.1.1 - θ)) ≤ δ^4*ℓ := by
  intro A ℓ d z u h0 h1 h2
  have ha : A.PosDef := comparison_pos p q θ s hi r L t
  have hl : (L:ℝ) ≤ ℓ := (clock_bounds L).2 t |>.1
  have hp := (Nat.cast_nonneg L : (0:ℝ) ≤ L).trans hl
  let b := s.1.2 *ᵥ (s.1.1-θ)
  let g := ∑ j ∈ range t, w j • z j
  let f := ∑ j ∈ range t, w j • d j
  let y := u.1.2 *ᵥ (u.1.1-θ)
  let x := A⁻¹ *ᵥ y
  have hx : energy A x = energy A⁻¹ y := by
    unfold energy x
    rw [inverse_action _ _ ha,dotProduct_comm]
  have hn : 0 ≤ energy A x := by simpa [energy] using ha.posSemidef.2 x
  have ht : y = b + g + f := by
    unfold y u
    rw [closed_normal_equation _ _ _ _ hi,add_assoc]
    unfold g f
    rw [← sum_add_distrib]
    refine congrArg (b + ·) (sum_congr rfl fun j _ => ?_)
    rw [← smul_add]
    simp [z,clean11,d]
  have hb : (b ⬝ᵥ x)^2 ≤ δ^4*ℓ/16 * energy A x := by
    refine (dual11 _ hi b x).trans (mul_le_mul ?_ ?_ (by simpa [energy] using hi.posSemidef.2 x) (by positivity))
    · unfold energy b
      rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ne_of_gt hi.det_pos)),one_mulVec,
        dotProduct_comm]
      exact h0.trans (by gcongr)
    · unfold A
      rw [comparison_energy]
      have h : 0 ≤ coordinateSquare x := sum_nonneg fun _ _ => sq_nonneg _
      exact le_trans (le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
        (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (mul_nonneg hp h))
  have hg : (g ⬝ᵥ x)^2 ≤ δ^4*ℓ/16 * energy A x :=
    (dual11 _ ha g x).trans (mul_le_mul_of_nonneg_right h1 hn)
  have hf : (f ⬝ᵥ x)^2 ≤ δ^4*ℓ/16 * energy A x := by
    have hz : ℓ * coordinateSquare x ≤ energy A x :=
      (le_add_of_nonneg_right (by positivity)).trans (scale_lower p q θ s hi r L t x)
    have h : coordinateSquare f ≤ (δ^2*ℓ/4)^2 := by
      rw [coordinate_square_euclidean]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    refine (dot_square_coordinate_bound f x).trans ((mul_le_mul_of_nonneg_right h
      (show 0 ≤ coordinateSquare x from sum_nonneg fun _ _ => sq_nonneg _)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ δ^4*ℓ)]
  change energy A⁻¹ y ≤ _
  rw [← hx]
  rcases hn.eq_or_lt with he|he
  · rw [← he]; positivity
  have hu : energy A x = b ⬝ᵥ x + g ⬝ᵥ x + f ⬝ᵥ x := by
    rw [hx]
    change y ⬝ᵥ x = _
    rw [ht,add_dotProduct,add_dotProduct]
  apply le_of_mul_le_mul_right _ he
  rw [← sq,hu]
  rw [hu] at hb hg hf hn
  linarith only [hb,hg,hf,sq_nonneg (b ⬝ᵥ x - g ⬝ᵥ x),sq_nonneg (b ⬝ᵥ x - f ⬝ᵥ x),
    sq_nonneg (g ⬝ᵥ x - f ⬝ᵥ x),mul_nonneg (mul_nonneg (pow_nonneg (sq_nonneg δ) 2) hp) hn]
end TAC
