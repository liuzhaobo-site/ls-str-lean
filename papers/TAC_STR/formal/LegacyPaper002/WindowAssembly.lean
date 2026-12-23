import LegacyPaper002.FutureTotal
import LegacyPaper002.BlockCoordinates

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment
universe u

theorem orthogonal_reverse {d : ℕ} (Q : Mat d) (hQ : Qᵀ*Q=1) : Q*Qᵀ=1 :=
  mul_eq_one_comm.mp hQ

theorem orthogonal_norm {d : ℕ} (Q : Mat d) (hQ : Qᵀ*Q=1) (x : Vec d) :
    ‖WithLp.toLp 2 (Q*ᵥx)‖ = ‖WithLp.toLp 2 x‖ := by
  have he : coordinateSquare (Q*ᵥx) = coordinateSquare x := by
    have h := congruence_pairing Q 1 x x
    simpa only [Matrix.mul_one,hQ,one_mulVec,coordinateSquare,dotProduct,pow_two] using h.symm
  rw [coordinate_square_euclidean,coordinate_square_euclidean] at he
  nlinarith [norm_nonneg (WithLp.toLp 2 (Q*ᵥx)),norm_nonneg (WithLp.toLp 2 x)]

theorem orthogonal_inverse_action {d : ℕ} (Q A : Mat d) (hQ : Qᵀ*Q=1)
    (hA : A.PosDef) (x : Vec d) :
    (Qᵀ*A*Q)⁻¹*ᵥ(Qᵀ*ᵥx) = Qᵀ*ᵥ(A⁻¹*ᵥx) := by
  have hB := congruence_positive Q A hQ hA
  apply_fun (fun y => (Qᵀ*A*Q)*ᵥy) using (fun v w h => by
    have he := congrArg (fun z => (Qᵀ*A*Q)⁻¹*ᵥz) h
    simpa only [mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'),one_mulVec] using he)
  dsimp only
  rw [inverse_action _ _ hB]
  simp only [← mulVec_mulVec]
  have hcancel (y : Vec d) : Q*ᵥ(Qᵀ*ᵥy)=y := by rw [mulVec_mulVec,orthogonal_reverse Q hQ,one_mulVec]
  rw [hcancel,inverse_action A x hA]

theorem leading_quadratic_lower {d : ℕ} (A : Mat (d+1)) (α : ℝ)
    (h : ∀ x, α*coordinateSquare x ≤ x ⬝ᵥ(A*ᵥx)) :
    ∀ x, α*coordinateSquare x ≤ x ⬝ᵥ(leadingBlock A*ᵥx) := by
  intro x
  let y : Vec (d+1) := Fin.lastCases 0 x
  have hy : leadingVector y=x := by ext i;simp [y,leadingVector]
  have hy0 : y (Fin.last d)=0 := by simp [y]
  have he : y ⬝ᵥ(A*ᵥy) = x ⬝ᵥ(leadingBlock A*ᵥx) := by
    have hs : y ⬝ᵥ(A*ᵥy) = leadingVector y ⬝ᵥleadingVector (A*ᵥy)+y (Fin.last d)*(A*ᵥy) (Fin.last d) :=
      Fin.sum_univ_castSucc _
    rw [hs,first_block_equation,hy,hy0,zero_smul,add_zero,zero_mul,add_zero]
  have hc : coordinateSquare y=coordinateSquare x := by rw [coordinate_square_split,hy,hy0];simp
  simpa only [hc,he] using h y

theorem sqrt_lower_power {d : ℕ} (A : Mat d) (hA : A.PosDef) (α p : ℝ)
    (hα : 0 < α) (hp : 0 ≤ p)
    (hlower : ∀ x, α*coordinateSquare x ≤ x ⬝ᵥ(A*ᵥx)) (x : Vec d) :
    ‖WithLp.toLp 2 x‖^p ≤ α^(-p/2)*‖WithLp.toLp 2 (CFC.sqrt A*ᵥx)‖^p := by
  have h := hlower x
  rw [coordinate_square_euclidean,← sqrt_energy A hA] at h
  have hpow := Real.rpow_le_rpow (mul_nonneg hα.le (sq_nonneg ‖WithLp.toLp 2 x‖)) h (div_nonneg hp (by norm_num : (0:ℝ) ≤ 2))
  rw [Real.mul_rpow hα.le (sq_nonneg _),← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (norm_nonneg _),← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (norm_nonneg _)] at hpow
  have he : (2:ℝ)*(p/2)=p := by ring
  norm_num only [Nat.cast_ofNat] at hpow
  rw [he] at hpow
  have hpα : 0 < α^(p/2) := Real.rpow_pos_of_pos hα _
  have hdiv : ‖WithLp.toLp 2 x‖^p ≤ ‖WithLp.toLp 2 (CFC.sqrt A*ᵥx)‖^p / α^(p/2) :=
    (le_div_iff₀ hpα).mpr (by nlinarith only [hpow])
  simpa only [div_eq_mul_inv,← Real.rpow_neg hα.le,neg_div,neg_mul,mul_comm] using hdiv

theorem block_inverse_power {d : ℕ} (A : Mat (d+1)) (hA : A.PosDef)
    (N : Vec (d+1)) (α b p : ℝ) (hα : 0 < α) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hlower : ∀ x, α*coordinateSquare x ≤ x ⬝ᵥ(A*ᵥx))
    (hdiag : A (Fin.last d) (Fin.last d) ≤ b*α) :
    ‖WithLp.toLp 2 (A⁻¹*ᵥN)‖^p ≤
      2^p*‖WithLp.toLp 2 ((leadingBlock A)⁻¹*ᵥleadingVector N)‖^p +
      (2^p*(b+2)^p*2^p)*α^(-p)*
        (|N (Fin.last d)|^p+|lastCross A ⬝ᵥ((leadingBlock A)⁻¹*ᵥleadingVector N)|^p) := by
  let x := A⁻¹*ᵥN
  have hE : (leadingBlock A).PosDef := principal_positive_definite ⟨Fin.castSucc,Fin.castSucc_injective d⟩ A hA
  have heq : leadingBlock A*ᵥleadingVector x+x (Fin.last d) • lastCross A=leadingVector N := by
    rw [← first_block_equation,inverse_action A N hA]
  have heql : lastCross A ⬝ᵥleadingVector x+A (Fin.last d) (Fin.last d)*x (Fin.last d)=N (Fin.last d) := by
    rw [← last_block_equation A hA.1,inverse_action A N hA]
  have hschur := block_schur_lower A hA.1 hE α hα.le hlower
  have hcross := block_schur_lower A hA.1 hE 0 le_rfl (fun y => by simpa only [zero_mul] using hA.posSemidef.2 y)
  have hc := leading_quadratic_lower A α hlower ((leadingBlock A)⁻¹*ᵥlastCross A)
  rw [inverse_action _ _ hE,coordinate_square_euclidean,dotProduct_comm] at hc
  have hn : ‖WithLp.toLp 2 ((leadingBlock A)⁻¹*ᵥlastCross A)‖ ≤ b+1 := by
    have hs : ‖WithLp.toLp 2 ((leadingBlock A)⁻¹*ᵥlastCross A)‖^2 ≤ b := by nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ((leadingBlock A)⁻¹*ᵥlastCross A)),sq_nonneg (b+1-‖WithLp.toLp 2 ((leadingBlock A)⁻¹*ᵥlastCross A)‖)]
  have hnorm := (vector_norm_split_bound x).trans (add_le_add_right
    (first_block_norm_bound _ hE _ _ _ _ heq) _)
  have hpoint : ‖WithLp.toLp 2 x‖ ≤ ‖WithLp.toLp 2 ((leadingBlock A)⁻¹*ᵥleadingVector N)‖+(b+2)*|x (Fin.last d)| := by
    nlinarith [mul_le_mul_of_nonneg_left hn (abs_nonneg (x (Fin.last d)))]
  have hpow := (Real.rpow_le_rpow (norm_nonneg _) hpoint hp).trans
    (sum_power_bound _ _ p (norm_nonneg _) (mul_nonneg (by linarith) (abs_nonneg _)) hp)
  rw [Real.mul_rpow (by linarith : 0 ≤ b+2) (abs_nonneg _)] at hpow
  have hz := last_block_power_bound _ hE _ _ _ _ _ _ α p heq heql hα hschur hp
  have hh := mul_le_mul_of_nonneg_left hz (mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) p) (Real.rpow_nonneg (by linarith : 0 ≤ b+2) p))
  dsimp only [x] at hpow hh
  nlinarith [hh]

end Paper002.Moment
