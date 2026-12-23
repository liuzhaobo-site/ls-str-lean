import TAC.Ideal11
import Paper.MatrixMaxDeterminant
namespace TAC
open Paper002 Paper002.Moment Paper002.Moment.BurstWindow Matrix Finset
open scoped MatrixOrder
set_option maxHeartbeats 1800000
variable (p q : ℕ) (θ : Vec (p+(q+1)))

-- main.tex 358–376. Comparison increments have a linear upper bound at an entry.
theorem ideal_half11
    (hB : ∀z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    (Y : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (s : ClosedState p q), s.1.2.PosDef →
    ∀ (r w : ℕ → ℝ), (∀ j, |r j| ≤ Y) → ∀ L : ℕ,
    K * (1 + coordinateSquare (closedTrajectory p q θ s r w 0)) ≤ L →
    ∀ t : ℕ, comparison9 p q θ s r L t ≤
      comparison9 p q θ s r L 0 + ((L:ℝ)/2*t) • (1 : Mat (p+(q+1))) := by
  obtain ⟨C,hC,hc⟩ := ideal_prefix11 p q θ hB Y
  obtain ⟨B,hB',hb⟩ := Arx.tail_row p q θ
  refine ⟨2*(1+C+B),by linarith,?_⟩
  intro s hi r w hr L he t
  by_cases h : t = 0
  · simp [h]
  have ht : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have ha := comparison_pos p q θ s hi r L
  apply Matrix.le_iff.mpr
  refine ⟨((ha 0).1.add (PosSemidef.one.smul (show 0 ≤ (L:ℝ)/2*t by positivity)).1).sub (ha t).1,?_⟩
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
  have hl : C * (a+t) + (t:ℝ)*B + t ≤ (L:ℝ)/2*t := by
    have hm : (1+C+B)*(1+a) ≤ (L:ℝ)/2 := by
      change 2*(1+C+B)*(1+a) ≤ (L:ℝ) at he
      linarith
    linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg t),
      mul_nonneg (mul_nonneg hB'.le h0) (Nat.cast_nonneg (α:=ℝ) t),
      mul_nonneg h0 (Nat.cast_nonneg (α:=ℝ) t),le_mul_of_one_le_right (mul_nonneg hC.le h0) ht]
  have hclk : clock9 L t ≤ clock9 L 0 + t :=
    ((clock_bounds L).2 t).2.trans (add_le_add ((clock_bounds L).2 0).1 le_rfl)
  unfold a at hl
  linarith only [hz,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg t),
    mul_le_mul_of_nonneg_right hclk hs,mul_le_mul_of_nonneg_right hl hs]

-- main.tex 341. The stopped parameter bound puts the whole prefix inside
-- the stability neighbourhood for varying coefficients.
theorem stopped_raw11
    (hB : ∀z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    (Y σ : ℝ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (s : ClosedState p q), s.1.2.PosDef →
    ∀ (r w : ℕ → ℝ), (∀ j, |r j| ≤ Y) → ∀ L T : ℕ, 1 ≤ L →
    coordinateSquare (closedTrajectory p q θ s r w 0) ≤ L →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → δ ≤ ε →
    |∑ j ∈ range T, (w j^2-σ^2)| ≤ δ^2*((L:ℝ)+T) →
    let run := closedRun p q θ s r w
    (∀ j < T, closedGain p q (run j) ≠ 0) →
    (∀ j < T, energy (comparison9 p q θ s r L j) ((run j).1.1-θ) < δ^2*clock9 L j/4) →
    ∑ j ∈ range T, coordinateSquare (closedTrajectory p q θ s r w j) ≤ C*((L:ℝ)+T) := by
  obtain ⟨ε,C,hε,hC,hu⟩ := GramCov.FrozenTracking.source_actual_raw_prefix_energy p q θ hB
  refine ⟨ε,C*(2+Y^2+σ^2),hε,by positivity,?_⟩
  intro s hi r w hr L T hL h0 δ hd hd1 he hw run hg hs
  have ht (j) (hj : j < T) : ‖WithLp.toLp 2 ((run j).1.1-θ)‖ ≤ ε := by
    have h := (scale_lower p q θ s hi r L j _).trans (hs j hj).le
    have hl : 0 < clock9 L j := lt_of_lt_of_le
      (by exact_mod_cast (show 0 < L by omega)) ((clock_bounds L).2 j).1
    have hx : coordinateSquare ((run j).1.1-θ) ≤ δ^2 := by
      apply le_of_mul_le_mul_left _ hl
      linarith only [h,mul_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j)
        (sq_nonneg ‖Arx.nv p q θ ((run j).1.1-θ)‖),mul_nonneg (sq_nonneg δ) hl.le]
    rw [coordinate_square_euclidean] at hx
    exact (le_of_sq_le_sq hx hd).trans he
  have hu' := hu s r w T hg ht
  simp_rw [← coordinate_square_euclidean] at hu'
  have hh : coordinateSquare (closedTrajectory p q θ s r w 0) = GuoBursts.physicalHistorySquare p q s +
        (closedInput p q s (r 0))^2 := GuoBursts.closed_regressor_square_decomposition p q s _
  have hy : ∑ j ∈ range T, r j^2 ≤ (T:ℝ)*Y^2 := by
    simpa using (sum_le_sum (s:=range T) fun j _ =>
      show r j^2 ≤ Y^2 by simpa using pow_le_pow_left₀ (abs_nonneg _) (hr j) 2)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hw
  refine hu'.trans ?_
  rw [mul_assoc,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ hC.le
  linarith only [hh,h0,sq_nonneg (closedInput p q s (r 0)),hy,le_trans (le_abs_self _) hw,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hd1 2) (by positivity : 0 ≤ (L:ℝ)+T),
    mul_nonneg (sq_nonneg σ) (Nat.cast_nonneg L),mul_nonneg (sq_nonneg Y) (Nat.cast_nonneg L),
    Nat.cast_nonneg (α:=ℝ) T]

-- main.tex 341–345. The determinant ratio uses the prior lower bound only.
theorem raw_log11 {d : ℕ} (M : Mat d) (hi : M.PosDef) (φ : ℕ → Vec d) (L T : ℕ)
    (hl : 1 ≤ L) (hlo : ∀ x, (L:ℝ)*coordinateSquare x ≤ energy M x)
    (C : ℝ) (hc : 0 < C)
    (hs : ∑ j ∈ range T, coordinateSquare (φ j) ≤ C*((L:ℝ)+T)) :
    Real.log ((information M φ T).det / M.det) ≤ (d:ℝ)*(C+1)*clock9 L T := by
  let A := information M φ T
  have ha : A.PosDef := information_positive_all _ _ hi _
  have hmono : M ≤ A := by
    unfold A information
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => (outer_positive (φ i)).nonneg)
  let b := (1+C)*(1+(T:ℝ))
  have hb : 0 < b := by unfold b; positivity
  have hu : A ≤ b • M := by
    apply Matrix.le_iff.mpr
    refine ⟨(hi.posSemidef.smul hb.le).1.sub ha.1,?_⟩
    intro x
    simp only [star_trivial,sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul]
    apply sub_nonneg.mpr
    unfold A
    rw [GramCov.RecordMeasure.information_quadratic_prefix]
    have hx : 0 ≤ coordinateSquare x := sum_nonneg fun _ _ => sq_nonneg _
    have h1 : (∑ j ∈ range T, (x ⬝ᵥ φ j)^2) ≤ coordinateSquare x * (C*((L:ℝ)+T)) := by
      refine (sum_le_sum fun j _ => dot_square_coordinate_bound x (φ j)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hs hx
    have ht : coordinateSquare x ≤ energy M x :=
      (le_mul_of_one_le_left hx (show (1:ℝ) ≤ L by exact_mod_cast hl)).trans (hlo x)
    have hz : 0 ≤ energy M x := hx.trans ht
    change energy M x + _ ≤ b * energy M x
    unfold b
    linarith only [h1,mul_le_mul_of_nonneg_left (hlo x) hc.le,
      mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ C*T),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) hz]
  have hd := GramCov.matrixmax_det_relative_upper M A hi ha hmono b hu
  have hd' := Real.log_le_log (div_pos ha.det_pos hi.det_pos) ((div_le_iff₀ hi.det_pos).mpr hd)
  rw [Real.log_pow] at hd'
  refine hd'.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  unfold b
  rw [Real.log_mul (by positivity) (by positivity)]
  have h0 : 1 ≤ clock9 L T := (show (1:ℝ) ≤ L by exact_mod_cast hl).trans ((clock_bounds L).2 T).1
  have ht : (L:ℝ) + Real.log (1+(T:ℝ)) < clock9 L T + 1 :=
    Nat.lt_floor_add_one _
  linarith only [ht,show (1:ℝ) ≤ L by exact_mod_cast hl,
    Real.log_le_sub_one_of_pos (by positivity : 0 < 1+C),le_mul_of_one_le_right hc.le h0]


-- main.tex 341–345. Apply the determinant bound on the physical stopped prefix.
theorem stopped_log11
    (hB : ∀z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    (Y σ : ℝ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (s : ClosedState p q), s.1.2.PosDef →
    ∀ (r w : ℕ → ℝ), (∀ j, |r j| ≤ Y) → ∀ L T : ℕ, 1 ≤ L →
    (∀ x, (L:ℝ)*coordinateSquare x ≤ energy s.1.2 x) →
    coordinateSquare (closedTrajectory p q θ s r w 0) ≤ L →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → δ ≤ ε →
    |∑ j ∈ range T, (w j^2-σ^2)| ≤ δ^2*((L:ℝ)+T) →
    let run := closedRun p q θ s r w
    (∀ j < T, closedGain p q (run j) ≠ 0) →
    (∀ j < T, energy (comparison9 p q θ s r L j) ((run j).1.1-θ) < δ^2*clock9 L j/4) →
    Real.log ((run T).1.2.det / s.1.2.det) ≤ C*clock9 L T := by
  obtain ⟨ε,C,hε,hC,hu⟩ := stopped_raw11 p q θ hB Y σ
  refine ⟨ε,((p+(q+1):ℕ):ℝ)*(C+1),hε,by positivity,?_⟩
  intro s hi r w hr L T hl hlo h0 δ hd hd1 he hw run hg hs
  unfold run
  rw [closed_information]
  exact raw_log11 s.1.2 hi _ L T hl hlo C hC (hu s hi r w hr L T hl h0 δ hd hd1 he hw hg hs)
end TAC
