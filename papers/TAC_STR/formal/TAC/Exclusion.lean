import TAC.Edges
namespace TAC
open Paper002 Matrix Filter Paper002.Moment.BurstWindow Polynomial
open scoped Topology
set_option maxHeartbeats 3000000
noncomputable section
variable (p q : ℕ) (θ : Vec (p+(q+1)))
def crossPoly (a v : Vec (p+(q+1))) :=
  -impulseOutputPolynomial p q a * impulseInputPolynomial p q v -
    impulseInputPolynomial p q a * (-impulseOutputPolynomial p q v)
def powerSum (m : ℕ) (P : ℝ[X]) := coordinateSquare (coeffVector m P)
def directionalEnergy {d : ℕ} (φ : ℕ → Vec d) (v : Vec d) (t : ℕ) :=
  ∑ i ∈ Finset.range t, (φ i ⬝ᵥ v)^2
def DirectionBound (φ : ℕ → Vec (p+(q+1))) (c : ℝ) :=
  ∀ᶠ N : ℕ in atTop, ∀ a v,
    c * powerSum (p+q) (crossPoly p q a v) * N ≤
    2 * (powerSum (p+q) (symbolMap p q θ a) *
      (↑(p+q+1:ℕ) * directionalEnergy φ v (p+q+N)) +
      powerSum (p+q) (symbolMap p q θ v) *
      (↑(p+q+1:ℕ) * directionalEnergy φ a (p+q+N)))

-- main.tex 239–243. Instantiate the theta estimate at 2T.
theorem theta_nonzero (φ : ℕ → Vec (p+(q+1))) (c : ℝ) (hc : 0 < c)
    (hb : DirectionBound p q θ φ c) (hB : impulseInputPolynomial p q θ ≠ 0)
    (v : ℕ → EuclideanSpace ℝ (Fin (p+(q+1)))) (u : EuclideanSpace ℝ (Fin (p+(q+1))))
    (hv : Tendsto v atTop (𝓝 u)) (hu : ‖u‖ = 1) (T : ℕ → ℕ) (ht : Tendsto T atTop atTop)
    (A B : ℝ) (ha : 0 < A) (hpos : 0 < B)
    (he : ∀ᶠ k in atTop, regressorEnergy φ (2*T k) ≤ A*T k ∧
      directionalEnergy φ (WithLp.ofLp (v k)) (2*T k) ≤ B * Real.log (T k)) :
    ∃ i < p+q+1, (symbolMap p q θ (WithLp.ofLp u)).coeff i ≠ 0 := by
  have hl : Tendsto (fun k => Real.log (T k) / (T k:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop.comp ht)
  let M := powerSum (p+q) (symbolMap p q θ θ)
  refine symbol_survives p q θ v u hv hu hB
    (2*↑(p+q+1:ℕ)*(M*B+A*coordinateSquare θ)/c) _ hl ?_
  have hN : Tendsto (fun k => 2*T k-(p+q)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [ht.eventually (eventually_ge_atTop (b+p+q))] with k hk using by omega
  filter_upwards [hN.eventually hb,he,ht.eventually (eventually_gt_atTop (p+q))] with k hk hk' htk
  let x := WithLp.ofLp (v k)
  have h := hk θ x
  rw [Nat.add_sub_of_le (by omega : p+q ≤ 2*T k),crossPoly,(theta_identity p q θ x).2] at h
  have hθ : 0 ≤ coordinateSquare θ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw := (projection_sum φ θ (2*T k)).trans (mul_le_mul_of_nonneg_right hk'.1 hθ)
  rw [mul_right_comm] at hw
  have hs (P : ℝ[X]) : 0 ≤ powerSum (p+q) P := by unfold powerSum coordinateSquare; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact theta_scale c B ↑(p+q+1:ℕ) M (A*coordinateSquare θ) _ _ _ _ (T k) _ _ hc hpos.le
    (by positivity) (hs _) (by positivity) (hs _) (hs _) (by exact_mod_cast (by omega : 0 < T k))
    (by exact_mod_cast (by omega : T k ≤ 2*T k-(p+q)))
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T k))) hk'.2 hw h


-- main.tex 245–258. Exclusion on the selected sequence.
theorem selected_exclusion (s : ClosedState p q) (hI : s.1.2.PosDef)
    (r w : ℕ → ℝ) (W : ℝ) (hw0 : 0 ≤ W)
    (hw : ∀ᶠ t : ℕ in atTop, ∑ i ∈ Finset.range t, w i^2 ≤ W*t)
    (c : ℝ) (hc : 0 < c) (hB : impulseInputPolynomial p q θ ≠ 0)
    (v : ℕ → EuclideanSpace ℝ (Fin (p+(q+1)))) (u : EuclideanSpace ℝ (Fin (p+(q+1))))
    (hv : Tendsto v atTop (𝓝 u)) (hu : ‖u‖ = 1) (hv1 : ∀ k, ‖v k‖ = 1)
    (T n : ℕ → ℕ) (ht : Tendsto T atTop atTop) (hn : Tendsto n atTop atTop)
    (A B K : ℝ) (ha : 0 < A) (hb : 0 < B) (hk : 0 ≤ K) :
    let φ := closedTrajectory p q θ s r w
    let g := gain s.1.2 φ
    DirectionBound p q θ φ c →
    Tendsto (fun k => g (n k)) atTop atTop →
    (∀ᶠ k in atTop, n k < T k ∧ regressorEnergy φ (2*T k) ≤ A*T k ∧
      directionalEnergy φ (WithLp.ofLp (v k)) (2*T k) ≤ B * Real.log (T k) ∧
      B * Real.log (T k) ≤ K*g (n k)) → False := by
  intro φ g hd hg he
  let L := fun k => B*Real.log (T k)
  let a := fun k => direction s.1.2 φ (n k)
  let b := fun k => WithLp.ofLp (v k)
  let Z := fun k => crossPoly p q (a k) (b k)
  let N := fun k => 2*T k-n k
  have hl : ∀ᶠ k in atTop, 0 ≤ L k ∧ L k ≤ K*g (n k) := by
    filter_upwards [he] with k h
    exact ⟨mul_nonneg hb.le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ T k from Nat.succ_le_of_lt
      (lt_of_le_of_lt (Nat.zero_le _) h.1)))),h.2.2.2⟩
  have hE : ∀ᶠ k in atTop, directionalEnergy φ (b k) (n k+N k) ≤ L k := by
    filter_upwards [he] with k h
    rw [show n k+N k = 2*T k by unfold N; have := h.1; omega]
    exact h.2.2.1
  have hP := projected_window_decay p q θ _ hI φ n N hg L K hk hl b hE
  have hZ : Tendsto (fun k => powerSum (p+q) (Z k) * (n k:ℝ)) atTop (𝓝 0) := by
    refine projected_decay p q θ _ hI φ n hn hg L K hk hl b ?_ ?_ c hc _
      (fun k => by unfold powerSum coordinateSquare; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    · intro k
      rw [coordinate_square_euclidean,show WithLp.toLp 2 (b k) = v k from rfl,hv1,one_pow]
    · filter_upwards [hE] with k h
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right _ (N k)))
        (fun _ _ _ => sq_nonneg _)) h
    · obtain ⟨l,hl'⟩ := eventually_atTop.mp hd
      filter_upwards [hn.eventually (eventually_ge_atTop (l+p+q))] with k h
      have h' := hl' (n k-(p+q)) (by omega) (a k) (b k)
      rw [Nat.add_sub_of_le (by omega : p+q ≤ n k)] at h'
      exact h'
  let x := fun k i => φ i ⬝ᵥ a k
  let y := fun k i => φ i ⬝ᵥ b k
  have hdeg (k) : (Z k).natDegree ≤ p+q := by
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add (lag_degrees p q (a k)).1 (lag_degrees p q (b k)).2))
      (natDegree_mul_le.trans ((Nat.add_le_add (lag_degrees p q (a k)).2 (lag_degrees p q (b k)).1).trans
        (Nat.add_comm q p).le)))
  obtain ⟨e,he0,he'⟩ := window_envelope (p+q) n N
    (fun k => symbolMap p q θ (a k)) (fun k => symbolMap p q θ (b k)) Z x y w W hw0 hn hw
    (fun k => ⟨symbol_degree p q θ _,symbol_degree p q θ _,hdeg k⟩)
    (fun k => trajectory_direction p q θ (a k) (b k) s r w) hP hZ
  obtain ⟨i,hi,hi'⟩ := theta_nonzero p q θ φ c hc hd hB v u hv hu T ht A B ha hb
    (he.mono fun _ h => ⟨h.2.1,h.2.2.1⟩)
  have hedge := projection_edges _ hI φ n T hg A (he.mono fun _ h => h.2.1)
  let f := fun k i => ((symbolMap p q θ (b k)).coeff i : ℂ)
  let F := fun i => ((symbolMap p q θ (WithLp.ofLp u)).coeff i : ℂ)
  obtain ⟨l,hl'⟩ := eventually_atTop.mp (he.and (hg.eventually (eventually_gt_atTop 0)))
  let z := fun k => k+l
  have hz : Tendsto z atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_right k l) tendsto_id
  have ht' (k) := hl' (z k) (Nat.le_add_left l k)
  refine symbol_contradiction (p+q+1) (fun k j => (x (z k) j : ℂ)) (f ∘ z) F
    (fun j hj => Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((symbol_limit p q θ v u hv ⟨j,hj⟩).comp hz))
    ⟨i,hi,Complex.ofReal_ne_zero.mpr hi'⟩ (n ∘ z) (N ∘ z) ?_ ?_
    (fun k => Real.sqrt (g (n (z k)))⁻¹) (fun k => A*T (z k)+1) (e ∘ z) ?_ ?_ ?_ ?_ ?_
    (he0.comp hz) (hz.eventually he')
  · intro k
    simp only [Function.comp_apply,N]
    have := (ht' k).1.1
    omega
  · intro k
    simpa [x,a] using congrArg Complex.ofReal (direction_energy _ φ hI (n (z k)) (ht' k).2).1
  · filter_upwards [(hn.comp hz).eventually (eventually_ge_atTop (p+q))] with k h using Nat.succ_le_succ h
  · filter_upwards [hz.eventually hedge] with k h
    intro j hj
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact h.1 j hj
  · filter_upwards [hz.eventually hedge] with k h
    intro j hj
    rw [Complex.norm_real,Real.norm_eq_abs]
    apply h.2
    simp only [Function.comp_apply,N] at hj
    have := (ht' k).1.1
    omega
  · simpa using (tendsto_inv_atTop_zero.comp (hg.comp hz)).sqrt
  · intro t ht0 ht1
    apply tail_zero (N ∘ z) (T ∘ z) (ht.comp hz) _ A t ha.le ht0 ht1
    exact Eventually.of_forall fun k => by
      simp only [Function.comp_apply,N]
      have := (ht' k).1.1
      omega
end
end TAC
