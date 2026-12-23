import TAC.Ideal11
namespace TAC
open Paper002 Paper002.Moment.BurstWindow Matrix Finset Real Polynomial
set_option maxHeartbeats 2500000
-- main.tex 388–396. The first output lag is feasible for every positive AR order.
theorem unit_test11 (p q : ℕ) (hp : 0 < p) (θ : Vec (p+(q+1))) :
    ∃ e : Vec (p+(q+1)), coordinateSquare e = 1 ∧
      symbolMap p q θ e - impulseInputPolynomial p q e = X * impulseInputPolynomial p q θ := by
  let i : Fin p := ⟨0,hp⟩
  let e : Vec (p+(q+1)) := Pi.single (Fin.castAdd (q+1) i) 1
  have hi : impulseInputPolynomial p q e = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have h : Fin.natAdd p j ≠ Fin.castAdd (q+1) i := by
      intro h
      have h' := congrArg Fin.val h
      simp [i] at h'
      omega
    simp [e,Pi.single_eq_of_ne h]
  have ho : impulseOutputPolynomial p q e = X := by
    unfold impulseOutputPolynomial
    rw [Finset.sum_eq_single i]
    · simp [e,i]
    · intro j _ h
      have h' : Fin.castAdd (q+1) j ≠ Fin.castAdd (q+1) i := by
        intro he
        exact h (Fin.ext (congrArg (@Fin.val (p+(q+1))) he))
      simp [e,Pi.single_eq_of_ne h']
    · simp
  refine ⟨e,by simp [e,coordinateSquare,Pi.single_apply,ite_pow],?_⟩
  simp only [symbolMap,LinearMap.coe_mk,AddHom.coe_mk,hi,ho]
  ring

-- main.tex 388–396 and 435–445. Neither constant depends on the stopping radius.
theorem test_energy11 (p q : ℕ) (hp : 0 < p) (θ : Vec (p+(q+1)))
    (hB : ∀z : ℂ, ‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q θ)).map Complex.ofRealHom).eval z≠0)
    (Y σ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : ClosedState p q), s.1.2.PosDef →
    ∀ (r w : ℕ → ℝ), (∀ j, |r j| ≤ Y) → ∀ (L : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
    coordinateSquare (closedTrajectory p q θ s r w 0) ≤ L →
    ‖GramCov.euclideanOperator s.1.2‖ ≤ exp L →
    (∀ t, |∑ j ∈ range t, (w j^2-σ^2)| ≤ δ^2*((L:ℝ)+t)) →
    ∀ V, optimal9 p q θ V → ∀ i : ℕ, ⌈exp (L:ℝ)⌉₊ ≤ i →
    let A := comparison9 p q θ s r L
    let u := fun j => if j = 0 then (0:ℝ) else w (j-1)
    (∀ x, energy (A i) x ≤ C*i*coordinateSquare x) ∧
    energy (A i) (V (A i)) + (∑ k ∈ range i,u k^2) ≤ C*i ∧
    (∑ k ∈ range i,w k^2) ≤ C*i := by
  obtain ⟨D,hD,hd⟩ := ideal_prefix11 p q θ hB Y
  obtain ⟨B,hb,hu⟩ := Arx.tail_row p q θ
  obtain ⟨e,he,he'⟩ := unit_test11 p q hp θ
  let K := 3+2*D+B
  have hk : 1 ≤ K := by unfold K; linarith
  have hk0 : 0 ≤ K := by linarith
  refine ⟨K+(2+σ^2),by linarith [sq_nonneg σ],?_⟩
  intro s hi r w hr L δ hδ hδ1 h0 hM hw V hv i hN A u
  have hi' := (Nat.le_ceil (exp (L:ℝ))).trans (Nat.cast_le.mpr hN)
  have hL : (L:ℝ) ≤ i := by linarith [Real.add_one_le_exp (L:ℝ)]
  have hm := hM.trans hi'
  have ht : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
  have ha (x : Vec (p+(q+1))) : energy (A i) x ≤ K*i*coordinateSquare x := by
    have hx : 0 ≤ coordinateSquare x := sum_nonneg fun _ _ => sq_nonneg _
    have h1 : energy s.1.2 x ≤ (i:ℝ)*coordinateSquare x := by
      apply le_of_sq_le_sq _ (by positivity)
      have h2 : coordinateSquare (s.1.2 *ᵥ x) ≤ (i:ℝ)^2*coordinateSquare x := by
        rw [coordinate_square_euclidean,coordinate_square_euclidean,← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (((GramCov.euclideanOperator s.1.2).le_opNorm (WithLp.toLp 2 x)).trans
            (mul_le_mul_of_nonneg_right hm (norm_nonneg _))) _
      refine (dot_square_coordinate_bound x _).trans ((mul_le_mul_of_nonneg_left h2 hx).trans_eq ?_)
      ring
    have hn := hu θ x (by simp)
    rw [Arx.row_norm] at hn
    have hz : (∑ j ∈ range i, (ideal9 p q θ s r j ⬝ᵥ x)^2) ≤
        D * ((i:ℝ)+i) * coordinateSquare x := by
      refine (sum_le_sum fun j _ => dot_square_coordinate_bound (ideal9 p q θ s r j) x).trans ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ((hd s r w hr i).trans
        (mul_le_mul_of_nonneg_left (add_le_add (h0.trans hL) le_rfl) hD.le)) hx
    have hclk := ((clock_bounds L).2 i).2.trans (add_le_add hL le_rfl)
    unfold A K
    rw [comparison_energy]
    linarith only [h1,hz,mul_le_mul_of_nonneg_left hn ht,mul_le_mul_of_nonneg_right hclk hx]
  have hw' : (∑ k ∈ range i,w k^2) ≤ (2+σ^2)*i := by
    have h := (le_abs_self _).trans (hw i)
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at h
    have h1 : δ^2 ≤ 1 := by simpa using pow_le_pow_left₀ hδ hδ1 2
    linarith only [h,hL,mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (L:ℝ)+i)]
  have hu' : (∑ k ∈ range i,u k^2) ≤ ∑ k ∈ range i,w k^2 := by
    cases i with
    | zero => simp
    | succ j =>
      rw [sum_range_succ',sum_range_succ (fun k => w k^2)]
      simpa [u] using le_add_of_nonneg_right (a:=∑ k ∈ range j,w k^2) (sq_nonneg (w j))
  have hv' := (hv _ (comparison_pos p q θ s hi r L i)).2.2 e he'
  have hv0 := ha e
  rw [he,mul_one] at hv0
  refine ⟨fun x => (ha x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ht)
    (sum_nonneg fun _ _ => sq_nonneg _)),?_,?_⟩
  · exact (add_le_add (hv'.trans hv0) (hu'.trans hw')).trans_eq (add_mul _ _ _).symm
  exact hw'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hk0) ht)
end TAC
