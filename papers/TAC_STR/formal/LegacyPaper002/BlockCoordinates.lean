import LegacyPaper002.CrossBlock

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology MatrixOrder
namespace Paper002.Moment

noncomputable def leadingBlock {d : ℕ} (A : Mat (d+1)) : Mat d := A.submatrix Fin.castSucc Fin.castSucc
noncomputable def lastCross {d : ℕ} (A : Mat (d+1)) : Vec d := fun i => A i.castSucc (Fin.last d)
noncomputable def leadingVector {d : ℕ} (x : Vec (d+1)) : Vec d := fun i => x i.castSucc

theorem first_block_equation {d : ℕ} (A : Mat (d+1)) (x : Vec (d+1)) :
    leadingVector (A*ᵥx) = leadingBlock A*ᵥleadingVector x + x (Fin.last d) • lastCross A := by
  ext i
  simp only [leadingVector,leadingBlock,lastCross,Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc,
    Matrix.submatrix,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem last_block_equation {d : ℕ} (A : Mat (d+1)) (hA : A.IsHermitian) (x : Vec (d+1)) :
    (A*ᵥx) (Fin.last d) = lastCross A ⬝ᵥ leadingVector x + A (Fin.last d) (Fin.last d)*x (Fin.last d) := by
  have hs (i : Fin d) : A (Fin.last d) i.castSucc = A i.castSucc (Fin.last d) := by
    simpa only [star_trivial] using hA.apply i.castSucc (Fin.last d)
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc,lastCross,leadingVector,hs]

theorem coordinate_square_split {d : ℕ} (x : Vec (d+1)) :
    coordinateSquare x = coordinateSquare (leadingVector x)+x (Fin.last d)^2 := by
  exact Fin.sum_univ_castSucc _

theorem full_quadratic_split {d : ℕ} (A : Mat (d+1)) (hA : A.IsHermitian) (x : Vec (d+1)) :
    x ⬝ᵥ(A*ᵥx) = leadingVector x ⬝ᵥ(leadingBlock A*ᵥleadingVector x) +
      2*x (Fin.last d)*(lastCross A ⬝ᵥleadingVector x)+A (Fin.last d) (Fin.last d)*x (Fin.last d)^2 := by
  have hfirst := first_block_equation A x
  have hlast := last_block_equation A hA x
  have hsplit : x ⬝ᵥ(A*ᵥx) = leadingVector x ⬝ᵥleadingVector (A*ᵥx)+x (Fin.last d)*(A*ᵥx) (Fin.last d) :=
    Fin.sum_univ_castSucc _
  rw [hsplit,hfirst,hlast,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm (leadingVector x) (lastCross A)]
  ring

theorem block_schur_lower {d : ℕ} (A : Mat (d+1)) (hA : A.IsHermitian)
    (hE : (leadingBlock A).PosDef) (α : ℝ) (hα : 0 ≤ α)
    (hlower : ∀ x : Vec (d+1), α*coordinateSquare x ≤ x ⬝ᵥ(A*ᵥx)) :
    α ≤ A (Fin.last d) (Fin.last d)-lastCross A ⬝ᵥ((leadingBlock A)⁻¹*ᵥlastCross A) := by
  let v := (leadingBlock A)⁻¹*ᵥlastCross A
  let x : Vec (d+1) := Fin.lastCases 1 (fun i => -v i)
  have hxE : leadingVector x = -v := by ext i;simp [x,leadingVector]
  have hxd : x (Fin.last d)=1 := by simp [x]
  have h := hlower x
  rw [full_quadratic_split A hA,coordinate_square_split,hxE,hxd] at h
  have he : leadingBlock A*ᵥv = lastCross A := inverse_action _ _ hE
  simp only [mulVec_neg,he,neg_dotProduct,dotProduct_neg,neg_neg,one_pow,mul_one,coordinateSquare] at h
  have hq : 0 ≤ ∑ i : Fin d, (-v i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hprod := mul_nonneg hα hq
  rw [dotProduct_comm v (lastCross A)] at h
  simp only [Pi.neg_apply] at h
  nlinarith [hprod]

theorem first_block_solution {d : ℕ} (E : Mat d) (hE : E.PosDef) (C N x : Vec d) (z : ℝ)
    (heq : E*ᵥx+z • C=N) : x = E⁻¹*ᵥN-z • (E⁻¹*ᵥC) := by
  have h := congrArg (fun v => E⁻¹*ᵥv) heq
  dsimp only at h
  rw [mulVec_add,mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE.det_pos.ne'),one_mulVec,mulVec_smul] at h
  exact eq_sub_of_add_eq h

theorem last_block_solution {d : ℕ} (E : Mat d) (hE : E.PosDef) (C N x : Vec d) (δ n z : ℝ)
    (heq : E*ᵥx+z • C=N) (hlast : C ⬝ᵥx+δ*z=n) :
    (δ-C ⬝ᵥ(E⁻¹*ᵥC))*z=n-C ⬝ᵥ(E⁻¹*ᵥN) := by
  rw [first_block_solution E hE C N x z heq,dotProduct_sub,dotProduct_smul,smul_eq_mul] at hlast
  nlinarith [hlast]

theorem vector_norm_split_bound {d : ℕ} (x : Vec (d+1)) :
    ‖WithLp.toLp 2 x‖ ≤ ‖WithLp.toLp 2 (leadingVector x)‖+|x (Fin.last d)| := by
  have h := coordinate_square_split x
  rw [coordinate_square_euclidean,coordinate_square_euclidean] at h
  nlinarith [norm_nonneg (WithLp.toLp 2 x),norm_nonneg (WithLp.toLp 2 (leadingVector x)),
    abs_nonneg (x (Fin.last d)),sq_abs (x (Fin.last d)),
    mul_nonneg (norm_nonneg (WithLp.toLp 2 (leadingVector x))) (abs_nonneg (x (Fin.last d)))]

theorem schur_solution_abs_bound (q z b α : ℝ) (hα : 0 < α) (hq : α ≤ q) (heq : q*z=b) :
    |z| ≤ |b|/α := by
  have h := congrArg abs heq
  rw [abs_mul,abs_of_pos (hα.trans_le hq)] at h
  apply (le_div_iff₀ hα).mpr
  nlinarith [mul_le_mul_of_nonneg_right hq (abs_nonneg z)]

theorem last_block_power_bound {d : ℕ} (E : Mat d) (hE : E.PosDef) (C N x : Vec d) (δ n z α p : ℝ)
    (heq : E*ᵥx+z • C=N) (hlast : C ⬝ᵥx+δ*z=n)
    (hα : 0 < α) (hschur : α ≤ δ-C ⬝ᵥ(E⁻¹*ᵥC)) (hp : 0 ≤ p) :
    |z|^p ≤ 2^p*α^(-p)*(|n|^p+|C ⬝ᵥ(E⁻¹*ᵥN)|^p) := by
  have hz := schur_solution_abs_bound _ z _ α hα hschur (last_block_solution E hE C N x δ n z heq hlast)
  have hb := abs_sub n (C ⬝ᵥ(E⁻¹*ᵥN))
  have hza := hz.trans (div_le_div_of_nonneg_right hb hα.le)
  have hpow := Real.rpow_le_rpow (abs_nonneg z) hza hp
  rw [Real.div_rpow (add_nonneg (abs_nonneg n) (abs_nonneg _)) hα.le,div_eq_mul_inv,
    ← Real.rpow_neg hα.le] at hpow
  have hs := mul_le_mul_of_nonneg_right (sum_power_bound |n| |C ⬝ᵥ(E⁻¹*ᵥN)| p
    (abs_nonneg _) (abs_nonneg _) hp) (Real.rpow_nonneg hα.le (-p))
  exact hpow.trans (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hs)

theorem first_block_norm_bound {d : ℕ} (E : Mat d) (hE : E.PosDef) (C N x : Vec d) (z : ℝ)
    (heq : E*ᵥx+z • C=N) :
    ‖WithLp.toLp 2 x‖ ≤ ‖WithLp.toLp 2 (E⁻¹*ᵥN)‖+|z| *‖WithLp.toLp 2 (E⁻¹*ᵥC)‖ := by
  rw [first_block_solution E hE C N x z heq]
  change ‖WithLp.toLp 2 (E⁻¹*ᵥN)-z • WithLp.toLp 2 (E⁻¹*ᵥC)‖ ≤ _
  simpa only [norm_smul,Real.norm_eq_abs] using
    norm_sub_le (WithLp.toLp 2 (E⁻¹*ᵥN)) (z • WithLp.toLp 2 (E⁻¹*ᵥC))

end Paper002.Moment
