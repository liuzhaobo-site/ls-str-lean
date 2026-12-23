import TAC.Scale10
namespace TAC
open Paper002 Paper002.Moment.BurstWindow Matrix Polynomial Finset
set_option maxHeartbeats 1500000
-- main.tex 305–313, 358–366, 568–575. Uniform bound for the physical noise transfer.
theorem noise_envelope (p q : ℕ) (θ : Vec (p+(q+1))) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (s : ClosedState p q), s.1.2.PosDef →
    ∀ (r : ℕ → ℝ) (L t : ℕ) (x : Vec (p+(q+1))),
    let A := comparison9 p q θ s r L t
    ((L:ℝ)+t)*‖Arx.nv p q θ x‖^2 ≤ B*energy A x ∧
    (∑ j ∈ range t,(x ⬝ᵥ ideal9 p q θ s r j)^2) ≤ energy A x := by
  obtain ⟨C,hC,hc⟩ := Arx.tail_row p q θ
  refine ⟨1+C,by linarith,?_⟩
  intro s hi r L t x A
  have hx := hc θ x (by simp)
  rw [Arx.row_norm] at hx
  have h0 : 0 ≤ coordinateSquare x := sum_nonneg fun _ _ => sq_nonneg _
  have hl := mul_le_mul_of_nonneg_right ((clock_bounds L).2 t).1 h0
  have hs := scale_lower p q θ s hi r L t x
  have ht := mul_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t) (sq_nonneg ‖Arx.nv p q θ x‖)
  have hu := mul_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L) h0
  constructor
  · unfold A
    linarith only [hs,hl,hu,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg L),
      mul_le_mul_of_nonneg_left (show (L:ℝ)*coordinateSquare x ≤ energy (comparison9 p q θ s r L t) x by
        linarith only [hl,ht,hs]) hC.le]
  unfold A
  rw [comparison_energy]
  simp_rw [dotProduct_comm x]
  have hb : 0 ≤ energy s.1.2 x := by simpa [energy] using hi.posSemidef.2 x
  linarith

theorem impulse_envelope (p q : ℕ) (θ : Vec (p+(q+1))) (c : ℕ → ℝ)
    (hc : Summable fun i => |c i|) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (s : ClosedState p q), s.1.2.PosDef →
    ∀ (r : ℕ → ℝ) (L t : ℕ) (x : Vec (p+(q+1))),
    let P := symbolMap p q θ x - impulseInputPolynomial p q x
    let f := fun n => PowerSeries.coeff n (PowerSeries.mk c * (P : PowerSeries ℝ))
    Summable (fun n => |f n|) ∧
    (∑' n, |f n|)^2 * ((L:ℝ)+t) ≤ J * energy (comparison9 p q θ s r L t) x := by
  obtain ⟨B,hB,hb⟩ := noise_envelope p q θ
  let D := (∑' i, |c i|)^2 * (((p+q:ℕ):ℝ)+1)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D*B,mul_nonneg hd (by linarith),?_⟩
  intro s hi r L t x P f
  have hp : P.natDegree ≤ p+q := (natDegree_sub_le _ _).trans
    (max_le (symbol_degree p q θ x) ((lag_degrees p q x).2.trans (Nat.le_add_left _ _)))
  obtain ⟨hs,hu⟩ := impulse_bound _ P hp c hc
  refine ⟨hs,?_⟩
  rw [coordinate_square_euclidean] at hu
  have hv : (∑' n, |f n|)^2 ≤ D * ‖Arx.nv p q θ x‖^2 := hu
  linarith only [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (L:ℝ)+t),
    mul_le_mul_of_nonneg_left (hb s hi r L t x).1 hd]
end TAC
