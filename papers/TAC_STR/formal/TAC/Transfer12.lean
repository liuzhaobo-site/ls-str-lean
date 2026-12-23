import TAC.Clock12
import TAC.Energy11
import TAC.Safety8

namespace TAC
open Paper002 Paper002.Moment Matrix Finset Real
set_option maxHeartbeats 2600000

variable (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q) (hi : s.1.2.PosDef)
  (r : ℕ → ℝ) (j : ℕ) (L : ℝ) (hj : 1 ≤ j) (hl : (j:ℝ) ≤ L) (hu : L < (j:ℝ)+1)

-- main.tex 308–311 (eq:betapoint), with the endpoint included.
def prefix12 (w : ℕ → ℝ) (R δ : ℝ) (t : ℕ) : Prop :=
  let run := closedRun p q θ s r w
  ∀ i < t, leverage (run i).1.2 (closedTrajectory p q θ s r w i) < δ ∧
    energy (comparison9 p q θ s r R i) ((run i).1.1-θ) < δ^2*clock9 R i/4

include hi hj hl hu

theorem prefix_transfer12 (w : ℕ → ℝ) (δ : ℝ) (hd : 0 < δ) (t : ℕ)
    (ht : prefix12 p q θ s r w L δ t) : prefix12 p q θ s r w j (2*δ) t := by
  intro i h
  exact (stopping12 p q θ s hi r j L hj hl hu i _ _ δ hd).1 (ht i h)

-- main.tex 315–328, eq:stopped2a–c and eq:uniformscore. The second
-- score uses the preceding innovation and the zero prehistory.
theorem energy_transfer12 (w c : ℕ → ℝ) (σ δ D : ℝ) (hd : 0 < δ) (hD : 0 ≤ D)
    (hb : bounds11 p q θ s r w c j (2*δ) D)
    (ht : two11 p q θ s r w c j (δ/4))
    (hscore : ∀ t, prefix12 p q θ s r w j (2*δ) t →
      let u := closedRun p q θ s r w t
      energy (comparison9 p q θ s r j t)⁻¹ (u.1.2 *ᵥ (u.1.1-θ)) ≤ (δ/2)^4*clock9 j t)
    (hw : ∀ t : ℕ, |∑ i ∈ range t, (w i^2-σ^2)| ≤ δ^2*((j:ℝ)+t)) :
    ∀ t, prefix12 p q θ s r w L δ t →
      let run := closedRun p q θ s r w
      let h := fun i => leverage (run i).1.2 (closedTrajectory p q θ s r w i)
      let e := closedResidual p q θ s r w
      let d := perturb11 p q θ c e
      let B := inverseSqrt (comparison9 p q θ s r L t)
      let z := ideal9 p q θ s r
      (∑ i ∈ range t, (e i^2 + h i*w i^2 + ‖WithLp.toLp 2 (d i)‖^2)) ≤ 3*D*clock9 L t ∧
      ‖WithLp.toLp 2 (∑ i ∈ range t, w i • d i)‖ ≤ 8*√D*δ^3*clock9 L t ∧
      |∑ i ∈ range t, (w i^2-σ^2)| ≤ δ^2*(L+t) ∧
      ‖WithLp.toLp 2 (B *ᵥ ((run t).1.2 *ᵥ ((run t).1.1-θ)))‖ +
        ‖WithLp.toLp 2 (B *ᵥ (∑ i ∈ range t, (if i=0 then (0:ℝ) else w (i-1)) • z i))‖
        ≤ δ^2*√(clock9 L t) := by
  intro t hx run h e d B z
  have hpre := prefix_transfer12 p q θ s hi r j L hj hl hu w δ hd t hx
  obtain ⟨h1,h2,h3,_,h4⟩ := hb t hpre
  have hcl := (clock12 j L hj hl hu t).1
  have h0 := (Nat.cast_nonneg j : 0 ≤ (j:ℝ)).trans ((clock_bounds j).2 t).1
  have hL := h0.trans hcl
  refine ⟨?_,?_,(hw t).trans (mul_le_mul_of_nonneg_left (add_le_add_right hl _) (sq_nonneg _)),?_⟩
  · simp only [← coordinate_square_euclidean,sum_add_distrib]
    linarith only [h1,h2,h4,mul_le_mul_of_nonneg_left hcl hD]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [← coordinate_square_euclidean,mul_pow,mul_pow,mul_pow,sq_sqrt hD]
    linarith only [h3,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hcl 2)
      (show 0 ≤ D*(2*δ)^6 by positivity)]
  · have hroot (x : Vec (p+(q+1))) (h : energy (comparison9 p q θ s r j t)⁻¹ x ≤
        (δ/2)^4*clock9 j t) :
        ‖WithLp.toLp 2 (B *ᵥ x)‖ ≤ δ^2/2*√(clock9 L t) := by
      apply le_of_sq_le_sq _ (by positivity)
      unfold B
      rw [inverse_sqrt_energy _ (comparison_pos p q θ s hi r L t),mul_pow,sq_sqrt hL]
      refine ((comparison12 p q θ s hi r j L hj hl hu t x).2.2.2.trans h).trans ?_
      linarith only [mul_le_mul_of_nonneg_left hcl (show 0 ≤ (δ/2)^4 by positivity),
        mul_nonneg (pow_nonneg hd.le 4) hL]
    rw [show δ^2*√(clock9 L t) = δ^2/2*√(clock9 L t)+δ^2/2*√(clock9 L t) by ring]
    refine add_le_add (hroot _ (hscore t hpre)) (hroot _ ((ht t).2.trans ?_))
    linarith only [mul_nonneg (pow_nonneg hd.le 4) h0]

-- main.tex 380–384 (eq:arx_noise).
theorem sum_transfer12 (w : ℕ → ℝ) (δ F : ℝ) (hd : 0 < δ) (hf : 0 ≤ F)
    (hs : ∀ t, prefix12 p q θ s r w j (2*δ) t →
      clock9 j t ≤ F*((j:ℝ)+∑ i ∈ range t, ‖Arx.nv p q θ ((closedRun p q θ s r w i).1.1-θ)‖^2)) :
    ∀ t, prefix12 p q θ s r w L δ t →
      clock9 L t ≤ 2*F*(L+∑ i ∈ range t, ‖Arx.nv p q θ ((closedRun p q θ s r w i).1.1-θ)‖^2) := by
  intro t h
  rw [mul_assoc]
  exact (clock12 j L hj hl hu t).2.trans (mul_le_mul_of_nonneg_left
    ((hs t (prefix_transfer12 p q θ s hi r j L hj hl hu w δ hd t h)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hl _) hf)) (by norm_num))

-- main.tex 492–494 (lem:arx_gram), as a quadratic form comparison.
theorem gram_transfer12 (w : ℕ → ℝ) (δ J σ : ℝ) (hd : 0 < δ)
    (hg : stopped_bounds p q θ s r w J (2*δ) σ j (clock9 j) (comparison9 p q θ s r j)) :
    ∀ t, prefix12 p q θ s r w L δ t → ∀ v, energy (comparison9 p q θ s r L t) v ≤
      2*J*energy (closedRun p q θ s r w t).1.2 v := by
  intro t h v
  have hpre := prefix_transfer12 p q θ s hi r j L hj hl hu w δ hd t h
  rw [mul_assoc]
  exact (comparison12 p q θ s hi r j L hj hl hu t v).2.1.trans
    (mul_le_mul_of_nonneg_left (hg.2.2.2.2.2.1 t hpre v).1 (by norm_num))

end TAC
