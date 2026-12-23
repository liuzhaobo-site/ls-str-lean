import TAC.Actual9
namespace TAC
open Paper002 Paper002.Moment.BurstWindow Matrix Finset Real
set_option maxHeartbeats 1600000
-- main.tex 305–313, 545–549. The prior clock is an integer restart stratum.
theorem clock_bounds (L : ℕ) :
    Monotone (clock9 L) ∧ ∀ t, (L:ℝ) ≤ clock9 L t ∧ clock9 L t ≤ (L:ℝ)+t := by
  constructor
  · intro i j hij
    unfold clock9
    exact Nat.cast_le.mpr (Nat.floor_mono (add_le_add le_rfl
      (log_le_log (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr hij)))))
  intro t
  unfold clock9
  have hl := log_nonneg (show 1 ≤ 1+(t:ℝ) by simp)
  constructor
  · exact Nat.cast_le.mpr (Nat.le_floor (le_add_of_nonneg_right hl))
  exact (Nat.floor_le (by positivity : 0 ≤ (L:ℝ)+log (1+(t:ℝ)))).trans
    (add_le_add le_rfl (by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+(t:ℝ))]))

theorem scale_lower (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hi : s.1.2.PosDef) (r : ℕ → ℝ) (L : ℝ) (t : ℕ) (x : Vec (p+(q+1))) :
    clock9 L t * coordinateSquare x + t*‖Arx.nv p q θ x‖^2 ≤
      energy (comparison9 p q θ s r L t) x := by
  rw [comparison_energy]
  have h0 : 0 ≤ energy s.1.2 x := by simpa [energy] using hi.posSemidef.2 x
  have h1 : 0 ≤ ∑ j ∈ range t, (ideal9 p q θ s r j ⬝ᵥ x)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem second_half (p q : ℕ) (θ : Vec (p+(q+1))) (s : ClosedState p q)
    (hi : s.1.2.PosDef) (r : ℕ → ℝ) (L T : ℕ) (δ : ℝ) (a : ℕ → Vec (p+(q+1)))
    (h : ∀ j < T, energy (comparison9 p q θ s r L j) (a j-θ) < δ^2*clock9 L j/4) :
    ∀ j ∈ Ico (T/2) T, (T:ℝ)*‖Arx.nv p q θ (a j-θ)‖^2 ≤
      δ^2*clock9 L T + ‖Arx.nv p q θ (a 0-θ)‖^2 := by
  intro j hj
  obtain ⟨h1,h2⟩ := mem_Ico.mp hj
  have h0 := (clock_bounds L).2 T
  have hn : 0 ≤ clock9 L T := (Nat.cast_nonneg L).trans h0.1
  by_cases hz : j = 0
  · subst j
    have ht : T = 1 := by omega
    rw [ht,Nat.cast_one,one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) ((Nat.cast_nonneg L).trans ((clock_bounds L).2 1).1))
  have ht : (T:ℝ) ≤ 3*j := by exact_mod_cast (show T ≤ 3*j by omega)
  have hc := (clock_bounds L).1 h2.le
  have hx : 0 ≤ coordinateSquare (a j-θ) := sum_nonneg fun _ _ => sq_nonneg _
  have hl := (scale_lower p q θ s hi r L j (a j-θ)).trans (h j h2).le
  linarith only [hl, mul_nonneg ((Nat.cast_nonneg L).trans ((clock_bounds L).2 j).1) hx,
    mul_le_mul_of_nonneg_right ht (sq_nonneg ‖Arx.nv p q θ (a j-θ)‖),
    mul_le_mul_of_nonneg_left hc (sq_nonneg δ),mul_nonneg (sq_nonneg δ) hn,
    sq_nonneg ‖Arx.nv p q θ (a 0-θ)‖]
-- main.tex 545–549. This includes T = 1, where the second half starts at zero.
theorem half_uniform (p q : ℕ) (θ : Vec (p+(q+1))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (s : ClosedState p q), s.1.2.PosDef →
    ∀ (r : ℕ → ℝ) (L T : ℕ), 1 ≤ L → ∀ (δ : ℝ) (a : ℕ → Vec (p+(q+1))),
    (∀ j < T, energy (comparison9 p q θ s r L j) (a j-θ) < δ^2*clock9 L j/4) →
    ∀ j ∈ Ico (T/2) T, (T:ℝ)*‖Arx.nv p q θ (a j-θ)‖^2 ≤
      K*δ^2*clock9 L T := by
  obtain ⟨B,hB,hb⟩ := Arx.tail_row p q θ
  refine ⟨1+B,by linarith,?_⟩
  intro s hi r L T hL δ a h j hj
  have hT : 0 < T := Nat.zero_lt_of_lt (mem_Ico.mp hj).2
  have h0 := (scale_lower p q θ s hi r L 0 (a 0-θ)).trans (h 0 hT).le
  rw [Nat.cast_zero,zero_mul,add_zero] at h0
  have hl : 1 ≤ clock9 L 0 := (show (1:ℝ) ≤ L by exact_mod_cast hL).trans ((clock_bounds L).2 0).1
  have ht := hl.trans ((clock_bounds L).1 (Nat.zero_le T))
  have hx : coordinateSquare (a 0-θ) ≤ δ^2/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < clock9 L 0 by linarith)
    linarith
  have hy := hb θ (a 0-θ) (by simp)
  rw [Arx.row_norm] at hy
  have hz := second_half p q θ s hi r L T δ a h j hj
  linarith only [hz,hy,mul_le_mul_of_nonneg_left hx hB.le,
    mul_le_mul_of_nonneg_left ht (mul_nonneg hB.le (sq_nonneg δ)),mul_nonneg hB.le (sq_nonneg δ)]
end TAC
