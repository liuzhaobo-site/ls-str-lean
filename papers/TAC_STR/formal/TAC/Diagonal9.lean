import TAC.Local9
import TAC.GramNew
import TAC.Exit8
namespace TAC.Arx
open Paper002 Paper002.Moment.BurstWindow Polynomial Matrix Finset
set_option maxHeartbeats 2000000
variable (p q : ℕ)
noncomputable def nv (θ x : Vec (p+(q+1))) : EuclideanSpace ℝ (Fin (p+q+1)) :=
  WithLp.toLp 2 (coeffVector (p+q) (symbolMap p q θ x - impulseInputPolynomial p q x))
noncomputable def bv (x : Vec (p+(q+1))) : EuclideanSpace ℝ (Fin (q+1)) :=
  WithLp.toLp 2 (fun j => x (Fin.natAdd p j))

-- main.tex 521–529. The affine window reverses exactly the nonconstant coefficients.
theorem row_norm (a x : Vec (p+(q+1))) :
    coordinateSquare ((noiseRow p q a)ᵀ *ᵥ x) = ‖nv p q a x‖^2 := by
  let P := symbolMap p q a x - impulseInputPolynomial p q x
  have he (j : Fin (p+q)) : ((noiseRow p q a)ᵀ *ᵥ x) j = P.coeff (p+q-j.val) := by
    let f : Vec (p+(q+1)) →ₗ[ℝ] ℝ := {
      toFun := fun y => (symbolMap p q a y - impulseInputPolynomial p q y).coeff (p+q-j.val)
      map_add' := by
        intro y z
        rw [map_add,show impulseInputPolynomial p q (y+z) =
          impulseInputPolynomial p q y + impulseInputPolynomial p q z by
            simp [impulseInputPolynomial,add_mul,Finset.sum_add_distrib],
          add_sub_add_comm,coeff_add]
      map_smul' := by
        intro c y
        rw [map_smul,show impulseInputPolynomial p q (c • y) =
          c • impulseInputPolynomial p q y by
            simp [impulseInputPolynomial,smul_eq_C_mul,mul_assoc,Finset.mul_sum],
          ← smul_sub,coeff_smul]; rfl }
    have hx : ∑ i, x i • (Pi.single i 1 : Vec (p+(q+1))) = x := by
      ext i; simp [Finset.sum_apply,Pi.single_apply]
    change (fun i => f (Pi.single i 1)) ⬝ᵥ x = f x
    rw [dotProduct_comm]
    simpa [dotProduct] using (congrArg f hx)
  unfold nv
  rw [← coordinate_square_euclidean]
  simp only [coordinateSquare,he,coeffVector,Fin.sum_univ_succ,Fin.val_zero,
    noise_zero,zero_pow (by decide : 2 ≠ 0),zero_add,Fin.val_succ]
  refine Finset.sum_bij' (fun i _ => i.rev) (fun i _ => i.rev)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun _ _ => Fin.rev_rev _)
    (fun _ _ => Fin.rev_rev _) ?_
  intro i _
  have hr : i.rev.val = p+q-(i.val+1) := by simp [Fin.rev]
  rw [hr,show p+q-(i.val+1)+1=p+q-i.val by omega]

-- main.tex 532–542. Product coefficient vectors without any coprimality premise.
theorem row_product (θ a x : Vec (p+(q+1))) :
    GramCov.productCoefficients (bv p q a) (nv p q θ x) -
    GramCov.productCoefficients (bv p q x) (nv p q θ (a-θ)) =
    GramCov.productCoefficients (bv p q θ) (nv p q a x) := by
  have hn (z y : Vec (p+(q+1))) : GramCov.finitePolynomial (nv p q z y) =
      symbolMap p q z y - impulseInputPolynomial p q y := by
    have ht : (symbolMap p q z y - impulseInputPolynomial p q y).natDegree ≤ p+q :=
      (natDegree_sub_le _ _).trans
        (max_le (symbol_degree p q z y) ((lag_degrees p q y).2.trans (Nat.le_add_left _ _)))
    exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le ht)
  have hb (y : Vec (p+(q+1))) : GramCov.finitePolynomial (bv p q y) =
      impulseInputPolynomial p q y := (input_polynomial_ofFn p q y).symm
  have hsub : impulseInputPolynomial p q (a-θ) = impulseInputPolynomial p q a -
      impulseInputPolynomial p q θ := by
    simp [impulseInputPolynomial,sub_mul,Finset.sum_sub_distrib]
  simp only [GramCov.productCoefficients,hn,hb,map_sub,hsub,(theta_identity p q θ θ).1]
  rw [← WithLp.toLp_sub, ← map_sub]
  congr 2
  simp only [symbolMap,LinearMap.coe_mk,AddHom.coe_mk]
  ring

-- main.tex 531–542. Add the omitted windows including the short prefix T<d.
theorem diagonal (θ : Vec (p+(q+1))) (c R B : ℝ)
    (hc : 0 < c) (hr : 0 ≤ R) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℕ) (a : ℕ → Vec (p+(q+1))) (x : Vec (p+(q+1)))
      (U Y Z : ℝ),
      let h := p+q
      let D := fun j => coordinateSquare ((noiseRow p q (a j))ᵀ *ᵥ x)
      let P := fun j => ‖GramCov.productCoefficients (bv p q (a j)) (nv p q θ x) -
        GramCov.productCoefficients (bv p q x) (nv p q θ (a j-θ))‖^2
      0 ≤ U → coordinateSquare x ≤ U → 0 ≤ Y →
      (∀ j < T, D j ≤ B*coordinateSquare x) →
      c*(Y+∑ j ∈ range (T-h), D j) ≤ R*coordinateSquare x + U →
      Z ≤ B*(U+Y) →
      Z + ∑ j ∈ range T, P j ≤ C*U := by
  obtain ⟨_,K,_,hk,hu⟩ := GramCov.finite_product_uniform_squared_gain (q+1) (p+q+1)
  let F := K*‖bv p q θ‖^2
  let H := (R+1)/c
  have hf : 0 ≤ F := by unfold F; positivity
  have hh : 0 < H := by unfold H; positivity
  refine ⟨1+B*(1+H)+F*(H+(p+q:ℕ)*B),by positivity,?_⟩
  intro T a x U Y Z h D P hU hx hy hd h1 h2
  have hi : Y + ∑ j ∈ range (T-h), D j ≤ H*U := by
    unfold H
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith [mul_le_mul_of_nonneg_left hx hr]
  have hnn : 0 ≤ ∑ j ∈ range (T-h), D j :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h3 : Z ≤ B*(1+H)*U := by
    rw [mul_assoc,add_mul,one_mul]
    exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) hb)
  have h4 : ∑ j ∈ range T, D j ≤ (H+(p+q:ℕ)*B)*U := by
    have htail : ∑ j ∈ Ico (T-h) T, D j ≤ (h:ℝ)*(B*U) := by
      refine (sum_le_sum (fun j hj => (hd j (mem_Ico.mp hj).2).trans
        (mul_le_mul_of_nonneg_left hx hb))).trans ?_
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : T-(T-h) ≤ h)) (by positivity)
    rw [← Finset.sum_range_add_sum_Ico D (Nat.sub_le T h)]
    rw [add_mul,mul_assoc]
    exact add_le_add (by linarith) htail
  have h5 : ∑ j ∈ range T, P j ≤ F*((H+(p+q:ℕ)*B)*U) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 hf)
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    unfold P D
    rw [row_product,row_norm]
    exact (hu _ _).2
  linarith
end TAC.Arx
