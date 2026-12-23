import TAC.ImpulseBound
import TAC.ExitProjection
namespace TAC
open Paper002 Paper002.Moment.BurstWindow Polynomial Matrix
set_option maxHeartbeats 1300000

-- main.tex 568–575. Only coefficients that can contribute need a noise bound.
theorem causal_peak (m n : ℕ) (P : ℝ[X]) (hp : P.natDegree ≤ m)
    (c x : ℕ → ℝ) (hc : Summable fun i => |c i|) (R : ℝ) (hr : 0 ≤ R)
    (hx : ∀ i ≤ n, i < n ∨ P.coeff 0 ≠ 0 → x i ^ 2 ≤ R) :
    (PowerSeries.coeff n (PowerSeries.mk c * (P : PowerSeries ℝ)*PowerSeries.mk x))^2 ≤
      (∑' i, |c i|)^2 * ((m:ℝ)+1) * coordinateSquare (coeffVector m P) * R := by
  let f := fun i => PowerSeries.coeff i (PowerSeries.mk c * (P : PowerSeries ℝ))
  obtain ⟨hs,hu⟩ := impulse_bound m P hp c hc
  have hd (i) (hi : i ∈ Finset.range (n+1)) :
      |f i * x (n-i)| ≤ |f i| * Real.sqrt R := by
    rw [abs_mul]
    by_cases h : n-i < n ∨ P.coeff 0 ≠ 0
    · exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hx _ (by omega) h)) (abs_nonneg _)
    push Not at h
    have h0 : i = 0 := by have := Finset.mem_range.mp hi; omega
    simp [f,h0,PowerSeries.coeff_mul,h.2]
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  have hb : |∑ i ∈ Finset.range (n+1), f i * x (n-i)| ≤ (∑' i, |f i|)*Real.sqrt R := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hd).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun _ _ => abs_nonneg _)) (Real.sqrt_nonneg _)
  have ht := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hr] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right hu hr)

-- main.tex 568–573. The contemporaneous innovation cancels for every direction.
theorem noise_zero (p q : ℕ) (θ v : Vec (p+(q+1))) :
    (symbolMap p q θ v - impulseInputPolynomial p q v).coeff 0 = 0 := by
  rw [← (theta_identity p q θ v).2]
  simp [impulseOutputPolynomial,Polynomial.coeff_mul]

-- main.tex 568–575. Bound the actual projection through, and including, exit.
theorem actual_peak (p q : ℕ) (θ : Vec (p+(q+1)))
    (hg : θ (Fin.natAdd p 0) ≠ 0)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) (R W : ℝ), 0 ≤ R → 0 ≤ W →
    (∀ i ≤ n, closedResidual p q θ s r w i ^ 2 ≤ R) →
    (∀ i < n, w i ^ 2 ≤ W) → ∀ v,
    let u : ClosedState p q := ((θ,s.1.2),s.2)
    let N := symbolMap p q θ v - impulseInputPolynomial p q v
    (closedTrajectory p q θ s r w n ⬝ᵥ v)^2 ≤
      3*(closedTrajectory p q θ u r 0 n ⬝ᵥ v)^2 +
      C*(coordinateSquare v*R + coordinateSquare (coeffVector (p+q) N)*W) := by
  obtain ⟨c,_,hc,_,hinv⟩ := GramCov.SourceWeak.minimum_phase_causal_inverse _ hB
  let D := (∑' i, |c i|)^2 * (((p+q:ℕ):ℝ)+1)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨3*D*(1+‖symbolOp p q θ‖^2),by positivity,?_⟩
  intro s r w n R W hr hw he hn v u N
  let T := symbolMap p q θ v
  have ht := symbol_degree p q θ v
  have hN : N.natDegree ≤ p+q := (natDegree_sub_le _ _).trans
    (max_le ht ((lag_degrees p q v).2.trans (Nat.le_add_left _ _)))
  have h1 := causal_peak _ n T ht c _ hc R hr (fun i hi _ => he i hi)
  have h2 := causal_peak _ n N hN c w hc W hw (fun i _ h =>
    hn i (h.resolve_right (fun h' => h' (noise_zero p q θ v))))
  have splitEq := congrArg (fun a => PowerSeries.mk c * a) (arx_transfer p q θ v s hg r w)
  dsimp only at splitEq
  rw [← mul_assoc,mul_comm (PowerSeries.mk c),hinv,one_mul,mul_add,
    ← mul_assoc,← mul_assoc (PowerSeries.mk c)] at splitEq
  have h3 := congrArg (PowerSeries.coeff n) splitEq
  simp only [PowerSeries.coeff_mk,sub_dotProduct,map_add] at h3
  have hT : (1-impulseOutputPolynomial p q θ)*impulseInputPolynomial p q v +
      impulseInputPolynomial p q θ*impulseOutputPolynomial p q v = T := by
    simp [T,symbolMap]
  rw [hT] at h3
  let x := closedTrajectory p q θ s r w n ⬝ᵥ v
  let y := closedTrajectory p q θ u r 0 n ⬝ᵥ v
  let a := PowerSeries.coeff n (PowerSeries.mk c * (T : PowerSeries ℝ)*PowerSeries.mk (closedResidual p q θ s r w))
  let b := PowerSeries.coeff n (PowerSeries.mk c * (N : PowerSeries ℝ)*PowerSeries.mk w)
  change x-y = a+b at h3
  have hx : x^2 ≤ 3*y^2 + 3*a^2 + 3*b^2 := by
    rw [show x = y+a+b by linarith only [h3]]
    linarith only [sq_nonneg (y-a),sq_nonneg (y-b),sq_nonneg (a-b)]
  have ha : a^2 ≤ D*(‖symbolOp p q θ‖^2 * coordinateSquare v)*R :=
    h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (symbol_bound p q θ v) hd) hr)
  have hb : b^2 ≤ D*coordinateSquare (coeffVector (p+q) N)*W := h2
  have hz (d : ℕ) (x : Vec d) : 0 ≤ coordinateSquare x := by rw [coordinate_square_euclidean]; positivity
  linarith only [hx,ha,hb,mul_nonneg (mul_nonneg hd (hz _ v)) hr,
    mul_nonneg (mul_nonneg (mul_nonneg hd (sq_nonneg ‖symbolOp p q θ‖)) (hz _ (coeffVector (p+q) N))) hw]
-- main.tex 568–573. Difference of adjacent centered sums.
theorem noise_peak (w : ℕ → ℝ) (σ L δ : ℝ) (t : ℕ)
    (hs : σ^2 ≤ δ^2*L)
    (hw : ∀ n ≤ t, |∑ i ∈ Finset.range n, (w i^2-σ^2)| ≤ δ^2*(L+n)) :
    ∀ i < t, w i^2 ≤ 3*δ^2*(L+t) := by
  intro i hi
  have ha := (le_abs_self _).trans (hw (i+1) hi)
  have hb := (neg_le_abs _).trans (hw i hi.le)
  rw [Finset.sum_range_succ,Nat.cast_add,Nat.cast_one] at ha
  have ht : (i:ℝ)+1 ≤ t := by exact_mod_cast hi
  linarith only [ha,hb,hs,mul_le_mul_of_nonneg_left ht (sq_nonneg δ),
    mul_le_mul_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) t) (sq_nonneg δ),sq_nonneg δ]

-- main.tex 561–577. Derive both strict bounds by induction on the actual run.
theorem physical_nonexit (p q : ℕ) (θ : Vec (p+(q+1)))
    (hg : θ (Fin.natAdd p 0) ≠ 0)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0)
    (J : ℝ) (hj : 0 < J) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ClosedState p q) (r w : ℕ → ℝ)
    (_hi : s.1.2.PosDef) (_hd : ∀ i, closedGain p q (closedRun p q θ s r w i) ≠ 0)
    (δ σ L : ℝ) (ℓ : ℕ → ℝ) (A : ℕ → Mat (p+(q+1))),
    let run := closedRun p q θ s r w
    let M := fun t => (run t).1.2
    let e := fun t => (run t).1.1 - θ
    let φ := closedTrajectory p q θ s r w
    let u : ClosedState p q := ((θ,s.1.2),s.2)
    let z := closedTrajectory p q θ u r 0
    let h := fun t => leverage (M t) (φ t)
    let N := fun v => coordinateSquare (coeffVector (p+q) (symbolMap p q θ v - impulseInputPolynomial p q v))
    let P := fun t => ∀ i < t, h i < δ ∧ energy (A i) (e i) < δ^2*ℓ i/4
    0 < δ → 0 ≤ L → σ^2 ≤ δ^2*L → Monotone ℓ → (∀ t, 0 < ℓ t) →
    K*δ^2 < 1/4 → K*δ < 1/2 → K*δ^4 ≤ 1/2 →
    (∀ t, (A t).PosDef) →
    (∀ t, P t → ∀ v, energy (A t) v ≤ J*energy (M t) v ∧
      ℓ t*coordinateSquare v ≤ energy (A t) v ∧
      (L+t)*N v ≤ J*energy (A t) v ∧ (z t ⬝ᵥ v)^2 ≤ J*δ^2*energy (A t) v) →
    (∀ t, P t → energy (A t)⁻¹ (M t *ᵥ e t) ≤ δ^4*ℓ t) →
    (∀ t, P t → |∑ i ∈ Finset.range t, (w i^2-σ^2)| ≤ δ^2*(L+t)) →
    ∀ t, h t < δ ∧ energy (A t) (e t) < δ^2*ℓ t/4 := by
  obtain ⟨C,hc,hpeak⟩ := actual_peak p q θ hg hB
  let K := (4+4*C)*J^2
  refine ⟨K,by unfold K; positivity,?_⟩
  intro s r w hi hd δ σ L ℓ A run M e φ u z h N P hδ hL hs hl hlp h1 h2 h3 ha gram score noise
  have hm (t) : (M t).PosDef := closed_information_positive p q θ s hi r w t
  have hh (t) : 0 ≤ h t := leverage_nonnegative _ _ (hm t)
  apply Nonexit.arx _ h ℓ K δ hδ hlp hh h1 h2 h3
  intro t ht
  have he (i) (hi : i ≤ t) := arx_comparison (A i) (M i) (e i) J δ (ℓ i)
    (ha i) hj.le (fun v => (gram i (fun j hj => ht j (hj.trans_le hi)) v).1)
    (score i (fun j hj => ht j (hj.trans_le hi)))
  constructor
  · exact (he t le_rfl).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show J^2 ≤ K by unfold K; nlinarith [mul_nonneg hc (sq_nonneg J)])
        (by positivity)) (hlp t).le)
  intro hx
  apply exit_projection _ _ (hm t) K δ (hδ.trans_le hx)
  intro v
  have hr (i) (hi : i ≤ t) : closedResidual p q θ s r w i ^2 ≤ h t*(J*δ^4*ℓ t) := by
    have hu : h i ≤ h t := hi.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun h => (ht i h).1.le.trans hx)
    have hy : closedResidual p q θ s r w i = -(φ i ⬝ᵥ e i) := by
      unfold closedResidual e
      rw [dotProduct_sub,show φ i ⬝ᵥ (run i).1.1 = r i from closed_ce _ _ _ _ (hd i)]
      unfold φ
      ring
    rw [hy,neg_sq]
    exact (GramCov.FIRGain.inverse_pairing (M i) (hm i) (φ i) (e i)).trans
      (mul_le_mul hu ((he i hi).1.trans (mul_le_mul_of_nonneg_left (hl hi) (by positivity)))
        (by simpa using (hm i).posSemidef.2 (e i)) (hh t))
  have hf := hpeak s r w t (h t*(J*δ^4*ℓ t)) (3*δ^2*(L+t)) (mul_nonneg (hh t) (by have := hlp t; positivity)) (by positivity)
    hr (noise_peak w σ L δ t hs (fun n hn => noise n fun j hj => ht j (hj.trans_le hn))) v
  obtain ⟨g,a,b,c⟩ := gram t ht v
  rw [dotProduct_comm v (φ t)]
  refine hf.trans ?_
  have h0 : 0 ≤ energy (M t) v := by simpa [energy] using (hm t).posSemidef.2 v
  have h4 := hh t
  unfold K
  linarith only [c.trans (mul_le_mul_of_nonneg_left g (by positivity)),
    mul_le_mul_of_nonneg_left (a.trans g) (show 0 ≤ C*h t*J*δ^4 by positivity),
    mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left g hj.le)) (show 0 ≤ C*δ^2 by positivity),
    show 0 ≤ J^2*δ^2*energy (M t) v by positivity,
    show 0 ≤ C*J^2*δ^2*energy (M t) v by positivity,
    show 0 ≤ J^2*δ^4*h t*energy (M t) v by positivity,
    show 0 ≤ C*J^2*δ^4*h t*energy (M t) v by positivity]
end TAC
