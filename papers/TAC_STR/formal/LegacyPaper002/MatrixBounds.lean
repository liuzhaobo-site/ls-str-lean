import LegacyPaper002.LocalPerformance

set_option autoImplicit false

namespace Paper002

open Matrix

noncomputable def bordered {d : ℕ} (E : Mat d) (C : Vec d) (a : ℝ) :
    Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ :=
  fromBlocks E (fun i _ => C i) (fun _ j => C j) (fun _ _ => a)

theorem bordered_quadratic {d : ℕ} (E : Mat d) (C x : Vec d) (a t : ℝ) :
    (Sum.elim x (fun _ : Fin 1 => t)) ⬝ᵥ
      (bordered E C a *ᵥ (Sum.elim x (fun _ : Fin 1 => t))) =
        x ⬝ᵥ (E *ᵥ x) + 2 * t * (C ⬝ᵥ x) + a * t ^ 2 := by
  have hc : (fun i (_ : Fin 1) => C i) *ᵥ (fun _ => t) = t • C := by
    ext i
    simp [mulVec, dotProduct, mul_comm]
  have hr : (fun (_ : Fin 1) j => C j) *ᵥ x = fun _ => C ⬝ᵥ x := rfl
  have hd : (fun (_ _ : Fin 1) => a) *ᵥ (fun _ => t) = fun _ => a * t := by
    ext i
    simp [mulVec, dotProduct]
  simp only [bordered, fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    hc, hr, hd, sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_smul]
  rw [dotProduct_comm x C]
  simp only [dotProduct, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    smul_eq_mul]
  ring

theorem schur_cross_bound {d : ℕ} (E : Mat d) (C : Vec d) (a : ℝ)
    (hE : E.PosDef) (hblock : (bordered E C a).PosSemidef) :
    C ⬝ᵥ (E⁻¹ *ᵥ C) ≤ a := by
  have h := hblock.2 (Sum.elim (-(E⁻¹ *ᵥ C)) (fun _ => 1))
  have htop : (fun i (_ : Fin 1) => C i) *ᵥ (fun _ => (1 : ℝ)) = C := by
    ext i
    simp [mulVec, dotProduct]
  have hbottom : (fun (_ : Fin 1) j => C j) *ᵥ (-(E⁻¹ *ᵥ C)) =
      fun _ => -(C ⬝ᵥ (E⁻¹ *ᵥ C)) := by
    ext i
    simp [mulVec, dotProduct, Finset.sum_neg_distrib]
  simp only [bordered, star_trivial, fromBlocks_mulVec, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr, mulVec_neg, inverse_action E C hE, htop, hbottom] at h
  simpa [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ, mulVec, sub_eq_add_neg] using h

theorem inverse_cross_norm_bound {d : ℕ} (E : Mat d) (C : Vec d) (a α : ℝ)
    (hE : E.PosDef) (hblock : (bordered E C a).PosSemidef) (hα : 0 < α)
    (hlower : ∀ x : Vec d, α * coordinateSquare x ≤ x ⬝ᵥ (E *ᵥ x)) :
    ‖WithLp.toLp 2 (E⁻¹ *ᵥ C)‖ ^ 2 ≤ a / α := by
  have hx := hlower (E⁻¹ *ᵥ C)
  rw [inverse_action E C hE, dotProduct_comm] at hx
  rw [← coordinate_square_euclidean]
  exact (le_div_iff₀ hα).mpr (by
    simpa only [mul_comm] using hx.trans (schur_cross_bound E C a hE hblock))

theorem inverse_quadratic_cauchy {d : ℕ} (E : Mat d) (x y : Vec d) (hE : E.PosDef) :
    (x ⬝ᵥ (E⁻¹ *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (E⁻¹ *ᵥ x)) * (y ⬝ᵥ (E⁻¹ *ᵥ y)) := by
  by_cases hx : x = 0
  · simp [hx]
  · have hp : 0 < x ⬝ᵥ (E⁻¹ *ᵥ x) := by
      simpa only [star_trivial] using hE.inv.2 x hx
    have h := hE.inv.posSemidef.2
      ((x ⬝ᵥ (E⁻¹ *ᵥ x)) • y - (x ⬝ᵥ (E⁻¹ *ᵥ y)) • x)
    simp only [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
    rw [symmetric_action E⁻¹ y x hE.inv] at h
    have hprod : 0 ≤ (x ⬝ᵥ (E⁻¹ *ᵥ x)) *
        ((x ⬝ᵥ (E⁻¹ *ᵥ x)) * (y ⬝ᵥ (E⁻¹ *ᵥ y)) -
          (x ⬝ᵥ (E⁻¹ *ᵥ y)) ^ 2) := by nlinarith [h]
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hp).mp hprod)

theorem inverse_weighted_pairing {d : ℕ} (E : Mat d) (x v : Vec d) (D : ℝ)
    (hE : E.PosDef) (hx : x ⬝ᵥ (E⁻¹ *ᵥ x) ≤ D) :
    (x ⬝ᵥ v) ^ 2 ≤ D * (v ⬝ᵥ (E *ᵥ v)) := by
  have h := inverse_quadratic_cauchy E x (E *ᵥ v) hE
  have hinv : E⁻¹ *ᵥ (E *ᵥ v) = v := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (ne_of_gt hE.det_pos)), one_mulVec]
  rw [hinv, dotProduct_comm (E *ᵥ v) v] at h
  have hp : 0 ≤ v ⬝ᵥ (E *ᵥ v) := by simpa only [star_trivial] using hE.posSemidef.2 v
  exact h.trans (mul_le_mul_of_nonneg_right hx hp)

theorem inverse_pairing_moment_bound {d : ℕ} (E : Mat d) (x v : Vec d) (D s : ℝ)
    (hE : E.PosDef) (hD : 0 ≤ D) (hs : 0 ≤ s)
    (hx : x ⬝ᵥ (E⁻¹ *ᵥ x) ≤ D) :
    |x ⬝ᵥ v| ^ s ≤ D ^ (s / 2) * (v ⬝ᵥ (E *ᵥ v)) ^ (s / 2) := by
  have hp : 0 ≤ v ⬝ᵥ (E *ᵥ v) := by simpa only [star_trivial] using hE.posSemidef.2 v
  have hb := inverse_weighted_pairing E x v D hE hx
  rw [← sq_abs] at hb
  calc
    |x ⬝ᵥ v| ^ s = (|x ⬝ᵥ v| ^ (2 : ℕ)) ^ (s / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      ring
    _ ≤ (D * (v ⬝ᵥ (E *ᵥ v))) ^ (s / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) hb (div_nonneg hs (by norm_num))
    _ = D ^ (s / 2) * (v ⬝ᵥ (E *ᵥ v)) ^ (s / 2) := Real.mul_rpow hD hp

theorem inverse_past_energy_contraction {d : ℕ} (E₀ E : Mat d) (N : Vec d)
    (h₀ : E₀.PosDef) (hE : E.PosDef)
    (hle : ∀ x : Vec d, x ⬝ᵥ (E₀ *ᵥ x) ≤ x ⬝ᵥ (E *ᵥ x)) :
    (E⁻¹ *ᵥ N) ⬝ᵥ (E₀ *ᵥ (E⁻¹ *ᵥ N)) ≤ N ⬝ᵥ (E₀⁻¹ *ᵥ N) := by
  have h := hle (E⁻¹ *ᵥ N)
  rw [inverse_action E N hE, dotProduct_comm (E⁻¹ *ᵥ N) N] at h
  exact h.trans (inverse_quadratic_antitone E₀ E h₀ hE hle N)

theorem restarted_past_pairing {d : ℕ} (E₀ E : Mat d) (x N : Vec d) (D : ℝ)
    (h₀ : E₀.PosDef) (hE : E.PosDef) (hD : 0 ≤ D)
    (hx : x ⬝ᵥ (E₀⁻¹ *ᵥ x) ≤ D)
    (hle : ∀ v : Vec d, v ⬝ᵥ (E₀ *ᵥ v) ≤ v ⬝ᵥ (E *ᵥ v)) :
    (x ⬝ᵥ (E⁻¹ *ᵥ N)) ^ 2 ≤ D * (N ⬝ᵥ (E₀⁻¹ *ᵥ N)) := by
  exact (inverse_weighted_pairing E₀ x _ D h₀ hx).trans
    (mul_le_mul_of_nonneg_left (inverse_past_energy_contraction E₀ E N h₀ hE hle) hD)

theorem dominated_block_schur {d : ℕ} (A E : Mat d) (C : Vec d) (a : ℝ)
    (hE : E.PosDef) (hblock : (bordered A C a).PosSemidef)
    (hle : ∀ x : Vec d, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (E *ᵥ x)) :
    C ⬝ᵥ (E⁻¹ *ᵥ C) ≤ a := by
  have h := hblock.2 (Sum.elim (-(E⁻¹ *ᵥ C)) (fun _ : Fin 1 => 1))
  simp only [star_trivial, bordered_quadratic, mulVec_neg, neg_dotProduct,
    dotProduct_neg, neg_neg, one_pow, mul_one] at h
  have hle' := hle (E⁻¹ *ᵥ C)
  rw [inverse_action E C hE, dotProduct_comm (E⁻¹ *ᵥ C) C] at hle'
  linarith

theorem zero_diagonal_cross {d : ℕ} (A : Mat d) (C : Vec d)
    (hblock : (bordered A C 0).PosSemidef) : C = 0 := by
  have hz (x : Vec d) : C ⬝ᵥ x = 0 := by
    have h (t : ℝ) : 0 ≤ (0 : ℝ) * (t * t) + (2 * (C ⬝ᵥ x)) * t + x ⬝ᵥ (A *ᵥ x) := by
      have hp := hblock.2 (Sum.elim x (fun _ : Fin 1 => t))
      simp only [star_trivial, bordered_quadratic] at hp
      nlinarith [hp]
    have hd := discrim_le_zero h
    dsimp only [discrim] at hd
    nlinarith [sq_nonneg (C ⬝ᵥ x)]
  ext i
  have hi := hz (Pi.single i 1)
  simpa using hi

theorem prior_energy_contraction {d : ℕ} (S₀ S : Mat d) (e : Vec d)
    (h₀ : S₀.PosDef) (hS : S.PosDef)
    (hle : ∀ x : Vec d, x ⬝ᵥ (S₀ *ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x)) :
    (S⁻¹ *ᵥ (S₀ *ᵥ e)) ⬝ᵥ (S *ᵥ (S⁻¹ *ᵥ (S₀ *ᵥ e))) ≤ e ⬝ᵥ (S₀ *ᵥ e) := by
  have h := inverse_quadratic_antitone S₀ S h₀ hS hle (S₀ *ᵥ e)
  have hinv : S₀⁻¹ *ᵥ (S₀ *ᵥ e) = e := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (ne_of_gt h₀.det_pos)), one_mulVec]
  rw [inverse_action S (S₀ *ᵥ e) hS, dotProduct_comm (S⁻¹ *ᵥ (S₀ *ᵥ e))]
  simpa only [hinv, dotProduct_comm (S₀ *ᵥ e) e] using h

theorem prior_euclidean_contraction {d : ℕ} (S₀ S : Mat d) (e : Vec d) (L : ℝ)
    (h₀ : S₀.PosDef) (hS : S.PosDef) (hL : 0 < L)
    (hle : ∀ x : Vec d, x ⬝ᵥ (S₀ *ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x))
    (hlower : ∀ x : Vec d, L * coordinateSquare x ≤ x ⬝ᵥ (S₀ *ᵥ x)) :
    ‖WithLp.toLp 2 (S⁻¹ *ᵥ (S₀ *ᵥ e))‖ ^ 2 ≤ (e ⬝ᵥ (S₀ *ᵥ e)) / L := by
  have h := ((hlower (S⁻¹ *ᵥ (S₀ *ᵥ e))).trans (hle _)).trans
    (prior_energy_contraction S₀ S e h₀ hS hle)
  rw [coordinate_square_euclidean] at h
  exact (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using h)

theorem normal_equation_no_exit {d : ℕ} (S₀ S : Mat d) (e₀ e N : Vec d) (L δ : ℝ)
    (h₀ : S₀.PosDef) (hS : S.PosDef) (hL : 0 < L) (hδ : 0 < δ)
    (hle : ∀ x : Vec d, x ⬝ᵥ (S₀ *ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x))
    (hlower : ∀ x : Vec d, L * coordinateSquare x ≤ x ⬝ᵥ (S₀ *ᵥ x))
    (hprior : (e₀ ⬝ᵥ (S₀ *ᵥ e₀)) / L ≤ δ ^ 2 / 16)
    (hnormal : S *ᵥ e = S₀ *ᵥ e₀ + N)
    (hnoise : ‖WithLp.toLp 2 (S⁻¹ *ᵥ N)‖ < δ / 2) :
    ‖WithLp.toLp 2 e‖ < δ := by
  have hnorm := (prior_euclidean_contraction S₀ S e₀ L h₀ hS hL hle hlower).trans hprior
  have hp : ‖WithLp.toLp 2 (S⁻¹ *ᵥ (S₀ *ᵥ e₀))‖ ≤ δ / 4 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 (S⁻¹ *ᵥ (S₀ *ᵥ e₀)))]
  have he : e = S⁻¹ *ᵥ (S₀ *ᵥ e₀) + S⁻¹ *ᵥ N := by
    have h := congrArg (fun x => S⁻¹ *ᵥ x) hnormal
    change S⁻¹ *ᵥ (S *ᵥ e) = S⁻¹ *ᵥ (S₀ *ᵥ e₀ + N) at h
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (ne_of_gt hS.det_pos)), one_mulVec, mulVec_add] at h
    exact h
  rw [he, WithLp.toLp_add]
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem stopped_estimates (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) (n : ℕ) :
    (stoppedRun p q truth s₀ r w M bad n).1.1.1 =
      estimates s₀.1.2 (stoppedPhi p q truth s₀ r w M bad)
        (fun j => stoppedPhi p q truth s₀ r w M bad j ⬝ᵥ truth + w j) s₀.1.1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change update _ _ _ _ = _
    rw [estimates, ← stopped_information, ← ih]
    rfl

theorem stopped_normal_equation (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) (n : ℕ) :
    (stoppedRun p q truth s₀ r w M bad n).1.1.2 *ᵥ
      ((stoppedRun p q truth s₀ r w M bad n).1.1.1 - truth) =
      s₀.1.2 *ᵥ (s₀.1.1 - truth) +
        ∑ j ∈ Finset.range n, w j • stoppedPhi p q truth s₀ r w M bad j := by
  rw [stopped_information, stopped_estimates]
  exact normal_equation _ _ _ _ _ hS n

theorem stopped_information_lower (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) (n : ℕ) (x : Vec (p + (q + 1))) :
    x ⬝ᵥ (s₀.1.2 *ᵥ x) ≤ x ⬝ᵥ ((stoppedRun p q truth s₀ r w M bad n).1.1.2 *ᵥ x) := by
  rw [stopped_information, information_quadratic]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem stopped_parameter_no_exit (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ) (M : ℕ)
    (bad : ℕ → ClosedState p q → Bool) (L δ : ℝ) (hL : 0 < L) (hδ : 0 < δ)
    (hlower : ∀ x : Vec (p + (q + 1)), L * coordinateSquare x ≤ x ⬝ᵥ (s₀.1.2 *ᵥ x))
    (hprior : ((s₀.1.1 - truth) ⬝ᵥ (s₀.1.2 *ᵥ (s₀.1.1 - truth))) / L ≤ δ ^ 2 / 16)
    (n : ℕ)
    (hnoise : ‖WithLp.toLp 2 ((stoppedRun p q truth s₀ r w M bad n).1.1.2⁻¹ *ᵥ
      (∑ j ∈ Finset.range n, w j • stoppedPhi p q truth s₀ r w M bad j))‖ < δ / 2) :
    parameterExit p q truth δ n (stoppedRun p q truth s₀ r w M bad n).1 = false := by
  apply (parameter_exit_euclidean p q truth δ hδ.le n _).mpr
  exact normal_equation_no_exit _ _ _ _ _ L δ hS
    (stopped_information_positive p q truth s₀ hS r w M bad n) hL hδ
    (stopped_information_lower p q truth s₀ r w M bad n) hlower hprior
    (stopped_normal_equation p q truth s₀ hS r w M bad n) hnoise

theorem dyadic_cross_series (s : ℝ) (hs : 2 < s) :
    Summable (fun k : ℕ => (2 : ℝ) ^ ((k : ℝ) / s - (k : ℝ) / 2)) := by
  have hn : 1 / s - (1 / 2 : ℝ) < 0 := by
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hs
    linarith
  have hr : 0 ≤ (2 : ℝ) ^ (1 / s - 1 / 2) := Real.rpow_nonneg (by norm_num) _
  have hl : (2 : ℝ) ^ (1 / s - 1 / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hn
  convert summable_geometric_of_lt_one hr hl using 1
  funext k
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

end Paper002
