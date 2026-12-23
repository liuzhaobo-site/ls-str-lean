import TAC.Static11
import TAC.Ideal11
import TAC.Safety8
namespace TAC
open Paper002 Paper002.Moment.BurstWindow Matrix Finset GramCov.SourceWeak GramCov.FrozenTracking
set_option maxHeartbeats 2600000
variable (p q : ℕ) (θ : Vec (p+(q+1)))
-- main.tex 288–300, 532, 568–575. The complete windows and the initial forcing
-- are bounded separately, so the pointwise estimate does not grow with time.
theorem ideal_point11 (hg : θ (Fin.natAdd p 0) ≠ 0)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0)
    (Y : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ClosedState p q) (r : ℕ → ℝ) (v : Vec (p+(q+1)))
      (U : ℝ), 0 ≤ U → (∀ j, |r j| ≤ Y) →
      (∑ i ∈ range (p+q), (ideal9 p q θ s r i ⬝ᵥ v)^2) ≤ U →
      coordinateSquare v ≤ U → ∀ t, (ideal9 p q θ s r t ⬝ᵥ v)^2 ≤ K*U := by
  let B := impulseInputPolynomial p q θ
  let m := p+q
  obtain ⟨c,_,hc,_,hinv⟩ := minimum_phase_causal_inverse B hB
  let D := (∑' i, |c i|)^2
  let H := (∑ i ∈ range (B.natDegree+1), |B.coeff i|)^2
  let A := ‖symbolOp p q θ‖^2*((m+1:ℕ):ℝ)*Y^2
  have hd : 0 ≤ D := sq_nonneg _
  have hh : 0 ≤ H := sq_nonneg _
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨D*(A+H),by positivity,?_⟩
  intro s r v U hu hr hi hv t
  let f := fun i => ideal9 p q θ s r i ⬝ᵥ v
  let g := fun i : ℕ => polynomialFilter B (extendZero f) (i:ℤ)
  have he : PowerSeries.mk g = (B : PowerSeries ℝ)*PowerSeries.mk f := by
    ext i
    rw [PowerSeries.coeff_mk]
    simpa [extendZero,g] using zero_prehistory_filter_series B (extendZero f)
      (fun j hj => by simp [extendZero,hj]) i
  have hb (i) : g i^2 ≤ (A+H)*U := by
    by_cases h : i < m
    · have hu' : |g i| ≤ (∑ k ∈ range (B.natDegree+1), |B.coeff k|)*Real.sqrt U := by
        unfold g
        rw [polynomial_filter_coefficients,sum_mul]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        unfold extendZero
        split
        · simp [Real.sqrt_nonneg]
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt ((single_le_sum (f:=fun j => f j^2) (fun _ _ => sq_nonneg _)
          (mem_range.mpr (show (↑i-(k:ℤ)).toNat < m by omega))).trans hi)
      have hx := pow_le_pow_left₀ (abs_nonneg _) hu' 2
      rw [sq_abs,mul_pow,Real.sq_sqrt hu] at hx
      exact hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) hu)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    have hv' := affine_window p q j θ θ v 0 r
    have hz : extendZero 0 = 0 := by funext i; simp [extendZero]
    dsimp only at hv'
    rw [hz,map_zero,Pi.zero_apply,add_zero] at hv'
    simp only [Pi.zero_apply,show (fun _ : Fin (p+q) => (0:ℝ)) = 0 from rfl,mulVec_zero,add_zero] at hv'
    have he' : g (m+j) = _ := (Arx.ideal_filter p q θ s hg r j v).trans hv'
    rw [he']
    have hy : (∑ i ∈ Ico j (j+m+1), r i^2) ≤ ((m+1:ℕ):ℝ)*Y^2 := by
      have hsum := sum_le_sum (s:=Ico j (j+m+1)) fun i _ =>
        show r i^2 ≤ Y^2 by simpa using pow_le_pow_left₀ (abs_nonneg _) (hr i) 2
      simpa [Nat.card_Ico,add_assoc] using hsum
    refine (Arx.row_upper p q θ v r j).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hh) hu)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) hy
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by unfold A; ring)
  have hf : PowerSeries.coeff t (PowerSeries.mk c * PowerSeries.mk g) = f t := by
    rw [he,← mul_assoc,mul_comm (PowerSeries.mk c),hinv,one_mul,PowerSeries.coeff_mk]
  change f t ^ 2 ≤ _
  rw [← hf,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  have hsum : |∑ i ∈ range (t+1), c i*g (t-i)| ≤ (∑' i, |c i|)*Real.sqrt ((A+H)*U) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun i => |c i| * Real.sqrt ((A+H)*U)) ?_).trans ?_)
    · intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hb _)) (abs_nonneg _)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hc.sum_le_tsum _ (fun _ _ => abs_nonneg _)) (Real.sqrt_nonneg _)
  have ht := pow_le_pow_left₀ (abs_nonneg _) hsum 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)] at ht
  rw [mul_assoc D]
  exact ht

-- main.tex 493–577. All scale constants precede the exit radius.
theorem stopped11
    (hB : ∀z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    (Y c R F : ℝ) (hc : 0<c) (hr : 0≤R) (hf : 1≤F) :
    ∃ H J C : ℝ, 0<H ∧ 0<J ∧ 0<C ∧
    ∀ (s : ClosedState p q) (r w : ℕ → ℝ) (L : ℕ) (δ σ : ℝ),
    let A := comparison9 p q θ s r L
    let run := closedRun p q θ s r w
    let M := fun i => (run i).1.2
    let e := fun i => (run i).1.1 - θ
    let φ := closedTrajectory p q θ s r w
    let h := fun i => leverage (M i) (φ i)
    let ε := closedResidual p q θ s r w
    let ℓ := clock9 L
    let P := fun t => ∀ i < t, h i < δ ∧ energy (A i) (e i) < δ^2*ℓ i/4
    s.1.2.PosDef → 1 ≤ L → 0 ≤ δ → δ ≤ 1 → δ ≤ |θ (Fin.natAdd p 0)| → H*δ ≤ 1/2 →
    (∀ i, |r i| ≤ Y) → (∀ i, closedGain p q (run i) ≠ 0) →
    (∀ v, L*coordinateSquare v ≤ energy s.1.2 v) →
    C*(1+coordinateSquare (φ 0)) ≤ δ^2*L → σ^2 ≤ δ^2*L →
    window_test p q θ s r w c R δ →
    (∀ T, P T → (∑ i ∈ range T, h i*(ε i+w i)^2) ≤ F*ℓ T) →
    (∀ T, P T → ℓ T ≤ F*(L + ∑ i ∈ range T, ‖Arx.nv p q θ (e i)‖^2)) →
    (∀ t, P t → energy (A t)⁻¹ (M t *ᵥ e t) ≤ δ^4*ℓ t) →
    (∀ t, |∑ i ∈ range t, (w i^2-σ^2)| ≤ δ^2*(L+t)) →
    stopped_bounds p q θ s r w J δ σ L ℓ A := by
  have hb : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0 := by
    intro z hz
    simpa only [Polynomial.eval_map,Polynomial.aeval_def,GramCov.GrowthState.trueInputCoefficients,
      input_polynomial_ofFn] using hB z hz
  have hg : θ (Fin.natAdd p 0) ≠ 0 := by
    simpa [impulseInputPolynomial,Fin.sum_univ_succ] using hb 0 (by simp)
  obtain ⟨H,hH,hgram⟩ := Arx.physical_gram p q θ hg hb c R F hc hr hf
  obtain ⟨B,hb1,hnoise⟩ := noise_envelope p q θ
  obtain ⟨K,hK,hpoint⟩ := ideal_point11 p q θ hg hb Y
  obtain ⟨D,hD,hpre⟩ := ideal_prefix11 p q θ hB Y
  let C := 1 + D*(1+((p+q:ℕ):ℝ))
  let J := 1+6*H+B+K
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hJ : 0 < J := by unfold J; linarith
  refine ⟨H,J,C,hH,hJ,by linarith,?_⟩
  intro s r w L δ σ A run M e φ h ε ℓ P hi hL hδ h1 hθ hsmall hy hgain hprior hinit hs hw hsum hlow hscore hsq
  have hl (j) : 0 < ℓ j := lt_of_lt_of_le (by exact_mod_cast (show 0 < L by omega)) ((clock_bounds L).2 j).1
  have hpos j := comparison_pos p q θ s hi r L j
  refine ⟨Nat.cast_nonneg _,hs,(clock_bounds L).1,hl,hpos,?_,hscore,fun t _ => hsq t⟩
  intro t ht v
  have hv : 0 ≤ coordinateSquare v := sum_nonneg fun _ _ => sq_nonneg _
  have hφ : 0 ≤ coordinateSquare (φ 0) := sum_nonneg fun _ _ => sq_nonneg _
  have h0 : 1 ≤ δ^2*L := le_trans (one_le_mul_of_one_le_of_one_le hC (le_add_of_nonneg_right hφ)) hinit
  have hz : (∑ i ∈ range (p+q), (ideal9 p q θ s r i ⬝ᵥ v)^2) ≤ δ^2*L*coordinateSquare v := by
    have hu := sum_le_sum (s:=range (p+q)) (fun i _ => dot_square_coordinate_bound (ideal9 p q θ s r i) v)
    rw [← sum_mul] at hu
    apply hu.trans
    apply mul_le_mul_of_nonneg_right _ hv
    refine (hpre s r w hy (p+q)).trans (le_trans ?_ hinit)
    change D*(coordinateSquare (φ 0)+((p+q:ℕ):ℝ)) ≤ _
    unfold C
    linarith only [hφ,hD,mul_nonneg (mul_nonneg hD.le (Nat.cast_nonneg (p+q))) hφ]
  have hz' := (mul_le_mul_of_nonneg_right (pow_le_one₀ hδ h1 (n:=2)) (Nat.cast_nonneg L : (0:ℝ) ≤ L))
  rw [one_mul] at hz'
  have ht0 := (mul_le_mul_of_nonneg_right hz' hv).trans (hprior v)
  have hF := le_mul_of_one_le_left ((mul_nonneg (Nat.cast_nonneg L) hv).trans (hprior v)) hf
  have hu := hgram s r w L t δ hi hL hδ h1 hθ hsmall hw (fun i _ => hgain i)
    (fun i hii => (ht i hii).1.le) (fun i hii => (ht i hii).2)
    (hsum t ht) (hlow t ht) v (hprior v) (hz.trans (ht0.trans hF))
  have ha : 0 ≤ energy (A t) v := by simpa [A,energy] using (hpos t).posSemidef.2 v
  have hm : 0 ≤ energy (M t) v := by
    simpa [M,run,energy] using (closed_information_positive p q θ s hi r w t).posSemidef.2 v
  have hscale : ℓ t*coordinateSquare v ≤ energy (A t) v :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg t) (sq_nonneg ‖Arx.nv p q θ v‖))).trans
      (scale_lower p q θ s hi r L t v)
  refine ⟨hu.trans (mul_le_mul_of_nonneg_right (by unfold J; linarith) hm),hscale,?_,?_⟩
  · change ((L:ℝ)+t)*coordinateSquare (coeffVector _ _) ≤ _
    rw [coordinate_square_euclidean]
    exact (hnoise s hi r L t v).1.trans (mul_le_mul_of_nonneg_right (by unfold J; linarith) ha)
  · have hpoint' := hpoint s r v _ (mul_nonneg (by linarith : 0 ≤ δ^2*L) hv) hy hz
      (le_mul_of_one_le_left hv h0) t
    apply hpoint'.trans
    rw [mul_assoc (δ^2),← mul_assoc K]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by unfold J; linarith : K ≤ J) (sq_nonneg _))
      ((mul_le_mul_of_nonneg_right ((clock_bounds L).2 t).1 hv).trans hscale)
      (mul_nonneg (Nat.cast_nonneg _) hv) (by positivity)
end TAC
