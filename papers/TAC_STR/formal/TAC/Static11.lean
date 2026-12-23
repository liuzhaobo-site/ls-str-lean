import TAC.Upper11
namespace TAC.Arx
open Paper002 Paper002.Moment.BurstWindow Matrix Polynomial Finset
set_option maxHeartbeats 2200000
-- main.tex 545–557. The input projection is a coordinate restriction.
theorem bv_bound (p q : ℕ) (x : Vec (p+(q+1))) :
    ‖bv p q x‖^2 ≤ coordinateSquare x := by
  unfold bv
  rw [← coordinate_square_euclidean,coordinateSquare,coordinateSquare,Fin.sum_univ_add (fun i : Fin (p+(q+1)) => x i^2) (a:=p) (b:=q+1)]
  exact le_add_of_nonneg_left (sum_nonneg (s:=univ) (f:=fun i : Fin p => x (Fin.castAdd (q+1) i)^2) (fun _ _ => sq_nonneg _))

-- main.tex 555–557. Only B ≠ 0 is needed. No coprimality assumption.
theorem injective_symbol (p q : ℕ) (θ : Vec (p+(q+1))) (hB : impulseInputPolynomial p q θ ≠ 0)
    (x : Vec (p+(q+1))) (hn : nv p q θ x = 0) (hb : bv p q x = 0) : x = 0 := by
  have hn' : symbolMap p q θ x - impulseInputPolynomial p q x = 0 := by
    ext i
    by_cases h : i ≤ p+q
    · exact congrArg (fun y : EuclideanSpace ℝ (Fin (p+q+1)) => WithLp.ofLp y (⟨i,by omega⟩ : Fin (p+q+1))) hn
    rw [coeff_eq_zero_of_natDegree_lt,coeff_zero]
    exact (natDegree_sub_le _ _).trans_lt (max_lt (lt_of_le_of_lt (symbol_degree p q θ _) (by omega))
      (lt_of_le_of_lt (lag_degrees p q _).2 (by omega)))
  have hb' (i : Fin (q+1)) : x (Fin.natAdd p i) = 0 :=
    congrArg (fun y : EuclideanSpace ℝ (Fin (q+1)) => WithLp.ofLp y i) hb
  have hi : impulseInputPolynomial p q x = 0 := by
    simp [impulseInputPolynomial,hb']
  simp only [symbolMap,LinearMap.coe_mk,AddHom.coe_mk,hi,mul_zero,zero_sub,sub_zero,
    neg_eq_zero,mul_eq_zero,hB,false_or] at hn'
  rw [output_polynomial_ofFn] at hn'
  have ha := (mul_eq_zero.mp hn').resolve_left X_ne_zero
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => hb' j) i
  have hj := congrArg (fun y : ℝ[X] => y.coeff j.val) ha
  simpa [ofFn_coeff_eq_val_of_lt _ j.isLt] using hj

theorem norm_equiv (p q : ℕ) (θ : Vec (p+(q+1))) (hB : impulseInputPolynomial p q θ ≠ 0) :
    ∃ J : ℝ, 0 < J ∧ ∀ x, ‖nv p q θ x‖^2 ≤ J*coordinateSquare x ∧
      coordinateSquare x ≤ J*(‖nv p q θ x‖^2+‖bv p q x‖^2) := by
  let L : EuclideanSpace ℝ (Fin (p+(q+1))) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin (p+q+1)) × EuclideanSpace ℝ (Fin (q+1))) := {
    toFun := fun x => (nv p q θ (WithLp.ofLp x),bv p q (WithLp.ofLp x))
    map_add' := by
      intro v w
      apply Prod.ext
      · ext i; simp [nv,coeffVector,impulseInputPolynomial,map_add,add_mul,Finset.sum_add_distrib]; ring
      · ext i; simp [bv]
    map_smul' := by
      intro c v
      apply Prod.ext
      · ext i; simp [nv,coeffVector,impulseInputPolynomial,smul_eq_C_mul,mul_assoc,← Finset.mul_sum]; ring
      · ext i; simp [bv] }
  have hk : LinearMap.ker L = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h := LinearMap.mem_ker.mp hx
    exact congrArg (WithLp.toLp 2) (injective_symbol p q θ hB (WithLp.ofLp x)
      (congrArg Prod.fst h) (congrArg Prod.snd h))
  obtain ⟨R,hr⟩ := LinearMap.exists_leftInverse_of_injective L hk
  let S := R.toContinuousLinearMap
  obtain ⟨C,hC,h⟩ := tail_row p q θ
  refine ⟨C+‖S‖^2,by positivity,fun x => ⟨?_,?_⟩⟩
  · have hx := h θ x (by simp)
    rw [row_norm] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _))
  let X := WithLp.toLp 2 x
  have hs : S (L X) = X := DFunLike.congr_fun hr X
  have hnorm : ‖L X‖^2 ≤ ‖nv p q θ x‖^2+‖bv p q x‖^2 := by
    change ‖(nv p q θ x,bv p q x)‖^2 ≤ _
    rw [Prod.norm_def]
    rcases le_total ‖nv p q θ x‖ ‖bv p q x‖ with h1|h1
    · rw [max_eq_right h1]; exact le_add_of_nonneg_left (sq_nonneg _)
    rw [max_eq_left h1]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hu := pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm (L X)) 2
  rw [hs,mul_pow] at hu
  rw [coordinate_square_euclidean]
  exact hu.trans (mul_le_mul (le_add_of_nonneg_left hC.le) hnorm (sq_nonneg _) (by positivity))

-- main.tex 545–549. Small error in the comparison metric preserves the gain.
theorem gain_range (p q : ℕ) (θ : Vec (p+(q+1))) (hg : θ (Fin.natAdd p 0) ≠ 0) :
    ∃ m D : ℝ, 0 < m ∧ 0 ≤ D ∧ ∀ (a : Vec (p+(q+1))) (δ : ℝ),
    δ ≤ 1 → 0 ≤ δ → δ ≤ |θ (Fin.natAdd p 0)| → coordinateSquare (a-θ) ≤ δ^2/4 →
    m ≤ ‖bv p q a‖^2 ∧ ‖bv p q a‖^2 ≤ D ∧ coordinateSquare a ≤ D := by
  let i := Fin.natAdd p (0 : Fin (q+1))
  have h0 : 0 ≤ coordinateSquare θ := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨(θ i)^2/4,2*coordinateSquare θ+1,div_pos (sq_pos_of_ne_zero hg) (by norm_num),by positivity,?_⟩
  intro a δ h1 hδ hd h
  have hu : coordinateSquare a ≤ 2*coordinateSquare θ+1 := by
    have h2 : coordinateSquare a ≤ 2*coordinateSquare θ+2*coordinateSquare (a-θ) := by
      unfold coordinateSquare
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [Pi.sub_apply]
      nlinarith [sq_nonneg (a j-2*θ j)]
    nlinarith only [h2,h,pow_le_pow_left₀ hδ h1 2]
  refine ⟨?_,(bv_bound p q a).trans hu,hu⟩
  have he : (a i-θ i)^2 ≤ δ^2/4 :=
    (single_le_sum (f:=fun j => (a-θ) j^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
  have ha : (a i)^2 ≤ ‖bv p q a‖^2 := by
    unfold bv
    rw [← coordinate_square_euclidean]
    exact single_le_sum (f:=fun j : Fin (q+1) => (a (Fin.natAdd p j))^2)
      (fun _ _ => sq_nonneg _) (mem_univ 0)
  have hy := pow_le_pow_left₀ hδ hd 2
  rw [sq_abs] at hy
  change δ^2 ≤ (θ i)^2 at hy
  nlinarith only [ha,he,hy,sq_nonneg (2*a i-θ i)]

-- main.tex 493–559. Only the weighted energy, cumulative noise, and initial transient
-- estimates are left as quantitative inputs to this pathwise comparison.
theorem physical_gram (p q : ℕ) (θ : Vec (p+(q+1))) (hg : θ (Fin.natAdd p 0) ≠ 0)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → Polynomial.aeval z (impulseInputPolynomial p q θ) ≠ 0)
    (c R F : ℝ) (hc : 0<c) (hr : 0≤R) (hf : 1≤F) :
    ∃ H : ℝ, 0 < H ∧ ∀ (s : ClosedState p q) (r w : ℕ → ℝ) (L T : ℕ) (δ : ℝ),
    let A := comparison9 p q θ s r L
    let run := closedRun p q θ s r w
    let a := fun j => (run j).1.1
    let M := fun j => (run j).1.2
    let φ := closedTrajectory p q θ s r w
    let h := fun i => leverage (M i) (φ i)
    let e := closedResidual p q θ s r w
    let ℓ := clock9 L
    s.1.2.PosDef → 1 ≤ L → 0 ≤ δ → δ ≤ 1 → δ ≤ |θ (Fin.natAdd p 0)| → H*δ ≤ 1/2 →
    window_test p q θ s r w c R δ →
    (∀ i < T, closedGain p q (run i) ≠ 0) →
    (∀ i < T, h i ≤ δ) →
    (∀ i < T, energy (A i) (a i-θ) < δ^2*ℓ i/4) →
    (∑ i ∈ range T, h i*(e i+w i)^2) ≤ F*ℓ T →
    ℓ T ≤ F*(L + ∑ i ∈ range T, ‖nv p q θ (a i-θ)‖^2) →
    ∀ x, L*coordinateSquare x ≤ energy s.1.2 x →
    (∑ i ∈ range (p+q), (ideal9 p q θ s r i ⬝ᵥ x)^2) ≤ F*energy s.1.2 x →
    energy (A T) x ≤ (1+6*H)*energy (M T) x := by
  have hb : impulseInputPolynomial p q θ ≠ 0 := by
    intro hx
    have h := hB 0 (by simp)
    simp [hx] at h
  obtain ⟨m,D,hm,hd,hg'⟩ := gain_range p q θ hg
  obtain ⟨J,hj,hj'⟩ := norm_equiv p q θ hb
  obtain ⟨H,hh,hu⟩ := compare_physical p q θ hg hB c R m D J D F hc hr hm hd hj hd hf
  refine ⟨H,hh,?_⟩
  intro s r w L T δ A run a M φ h e ℓ hi hL hδ h1 hθ hsmall hwin hgain hlev henergy hsum hlow x hx hinit
  refine hu s r w L T δ hi hL hδ h1 hsmall hwin hgain hlev henergy ?_ hsum hlow x hx hinit
    (bv_bound p q x) (hj' x).1 (hj' x).2
  intro i hii
  refine hg' (a i) δ h1 hδ hθ ?_
  have hl : 0 < ℓ i := lt_of_lt_of_le (by exact_mod_cast (show 0 < L by omega)) ((clock_bounds L).2 i).1
  have hh' := (scale_lower p q θ s hi r L i (a i-θ)).trans (henergy i hii).le
  apply le_of_mul_le_mul_left _ hl
  change ℓ i * coordinateSquare (a i-θ) + _ ≤ _ at hh'
  linarith only [hh',mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) (sq_nonneg ‖nv p q θ (a i-θ)‖)]
end TAC.Arx
