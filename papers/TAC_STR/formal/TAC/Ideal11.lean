import TAC.Envelope10
import Paper.BurstActualRawEnergy
namespace TAC
open Paper002 Paper002.Moment Paper002.Moment.BurstWindow Matrix Finset
open scoped MatrixOrder
set_option maxHeartbeats 1800000
variable (p q : ℕ) (θ : Vec (p+(q+1)))

-- main.tex 288–300. Keep both histories but remove the current input before using stability.
theorem ideal_prefix11
    (hB : ∀z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    (Y : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ClosedState p q) (r w : ℕ → ℝ), (∀ j, |r j| ≤ Y) →
    ∀ t, ∑ j ∈ range t, coordinateSquare (ideal9 p q θ s r j) ≤
      C * (coordinateSquare (closedTrajectory p q θ s r w 0) + t) := by
  obtain ⟨δ,C,hδ,hC,hu⟩ := GramCov.FrozenTracking.source_actual_raw_prefix_energy p q θ hB
  have hb : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0 := by
    intro z hz
    simpa only [Polynomial.eval_map,Polynomial.aeval_def,GramCov.GrowthState.trueInputCoefficients,
      input_polynomial_ofFn] using hB z hz
  have hg : θ (Fin.natAdd p 0) ≠ 0 := by
    simpa [impulseInputPolynomial,Fin.sum_univ_succ] using hb 0 (by simp)
  refine ⟨C*(1+Y^2),by positivity,?_⟩
  intro s r w hr t
  let u : ClosedState p q := ((θ,s.1.2),s.2)
  have hi (j) : (closedRun p q θ u r 0 j).1.1 = θ := by
    induction j with
    | zero => rfl
    | succ j ih => simp [closedRun,closedStep,update,ih]
  have h := hu u r 0 t (fun i _ => by rwa [closedGain,hi]) (fun i _ => by simpa [hi] using hδ.le)
  simp only [← coordinate_square_euclidean,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero] at h
  have h0 : coordinateSquare (closedTrajectory p q θ s r w 0) = GuoBursts.physicalHistorySquare p q u +
        (closedInput p q s (r 0))^2 := GuoBursts.closed_regressor_square_decomposition p q s _
  have hy : ∑ j ∈ range t, r j^2 ≤ (t:ℝ)*Y^2 := by
    simpa using (sum_le_sum (s:=range t) fun j _ =>
      show r j^2 ≤ Y^2 by simpa using pow_le_pow_left₀ (abs_nonneg _) (hr j) 2)
  refine h.trans ?_
  rw [mul_assoc,h0]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [hy,Nat.cast_nonneg (α:=ℝ) t,sq_nonneg (closedInput p q s (r 0)),
      mul_nonneg (sq_nonneg Y) (GuoBursts.physical_history_square_nonneg p q u),
      mul_nonneg (sq_nonneg Y) (sq_nonneg (closedInput p q s (r 0)))]) hC.le

-- main.tex 358–376. Comparison increments have a linear upper bound at an entry.
theorem ideal_upper11
    (hB : ∀z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    (Y : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (s : ClosedState p q), s.1.2.PosDef →
    ∀ (r w : ℕ → ℝ), (∀ j, |r j| ≤ Y) → ∀ L : ℕ,
    K * (1 + coordinateSquare (closedTrajectory p q θ s r w 0)) ≤ L →
    ∀ t : ℕ, comparison9 p q θ s r L t ≤
      comparison9 p q θ s r L 0 + ((L:ℝ)*t) • (1 : Mat (p+(q+1))) := by
  obtain ⟨C,hC,hc⟩ := ideal_prefix11 p q θ hB Y
  obtain ⟨B,hB',hb⟩ := Arx.tail_row p q θ
  refine ⟨1+C+B,by linarith,?_⟩
  intro s hi r w hr L he t
  by_cases h : t = 0
  · simp [h]
  have ht : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have ha := comparison_pos p q θ s hi r L
  apply Matrix.le_iff.mpr
  refine ⟨((ha 0).1.add (PosSemidef.one.smul (show 0 ≤ (L:ℝ)*t by positivity)).1).sub (ha t).1,?_⟩
  intro x
  have hx : x ⬝ᵥ x = coordinateSquare x := by simp [dotProduct,coordinateSquare,sq]
  simp only [star_trivial,sub_mulVec,dotProduct_sub,add_mulVec,dotProduct_add,smul_mulVec,
    dotProduct_smul,smul_eq_mul,one_mulVec,hx]
  apply sub_nonneg.mpr
  change energy (comparison9 p q θ s r L t) x ≤ energy (comparison9 p q θ s r L 0) x + _
  rw [comparison_energy,comparison_energy,sum_range_zero,Nat.cast_zero,zero_mul,add_zero,add_zero]
  have hs : 0 ≤ coordinateSquare x := sum_nonneg fun _ _ => sq_nonneg _
  have hn := hb θ x (by simp)
  rw [Arx.row_norm] at hn
  have hz : (∑ j ∈ range t, (ideal9 p q θ s r j ⬝ᵥ x)^2) ≤
      C * (coordinateSquare (closedTrajectory p q θ s r w 0) + t) * coordinateSquare x := by
    refine (sum_le_sum fun j _ => dot_square_coordinate_bound (ideal9 p q θ s r j) x).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hc s r w hr t) hs
  let a := coordinateSquare (closedTrajectory p q θ s r w 0)
  have h0 : 0 ≤ a := sum_nonneg fun _ _ => sq_nonneg _
  have hl : C * (a+t) + (t:ℝ)*B + t ≤ (L:ℝ)*t := by
    have hm : (1+C+B)*(1+a) ≤ (L:ℝ) := he
    linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg t),
      mul_nonneg (mul_nonneg hB'.le h0) (Nat.cast_nonneg (α:=ℝ) t),
      mul_nonneg h0 (Nat.cast_nonneg (α:=ℝ) t),le_mul_of_one_le_right (mul_nonneg hC.le h0) ht]
  have hclk : clock9 L t ≤ clock9 L 0 + t :=
    ((clock_bounds L).2 t).2.trans (add_le_add ((clock_bounds L).2 0).1 le_rfl)
  unfold a at hl
  linarith only [hz,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg t),
    mul_le_mul_of_nonneg_right hclk hs,mul_le_mul_of_nonneg_right hl hs]
end TAC
