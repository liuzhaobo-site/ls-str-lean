import Paper.RLS
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.QuadraticDiscriminant

set_option autoImplicit false

namespace GramCov
open Matrix RLS

theorem orthogonal_reverse {d : ℕ} (Q : Mat d) (hQ : Qᵀ * Q = 1) : Q * Qᵀ = 1 :=
  Matrix.mul_eq_one_comm.mp hQ

theorem frame_product {d : ℕ} (Q : Mat d) (hQ : Qᵀ * Q = 1) (a b : Vec d) :
    (Q * diagonal a * Qᵀ) * (Q * diagonal b * Qᵀ) =
      Q * diagonal (fun i => a i * b i) * Qᵀ := by
  calc
    _ = Q * diagonal a * (Qᵀ * Q) * diagonal b * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hQ, Matrix.mul_one, Matrix.mul_assoc Q, diagonal_mul_diagonal]

noncomputable def gramInverse {d : ℕ} (G : Mat d) (hG : G.IsHermitian) : Mat d :=
  (hG.eigenvectorUnitary : Mat d) * diagonal (fun i => (hG.eigenvalues i)⁻¹) *
    (hG.eigenvectorUnitary : Mat d)ᵀ

theorem gram_frame_orthogonal {d : ℕ} (G : Mat d) (hG : G.IsHermitian) :
    (hG.eigenvectorUnitary : Mat d)ᵀ * (hG.eigenvectorUnitary : Mat d) = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    unitary.coe_star_mul_self hG.eigenvectorUnitary

theorem gram_spectral {d : ℕ} (G : Mat d) (hG : G.IsHermitian) :
    G = (hG.eigenvectorUnitary : Mat d) * diagonal hG.eigenvalues *
      (hG.eigenvectorUnitary : Mat d)ᵀ := by
  simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hG.spectral_theorem

theorem gram_inverse_positive {d : ℕ} (G : Mat d) (hG : G.PosSemidef) :
    (gramInverse G hG.1).PosSemidef := by
  have hD : (diagonal (fun i => (hG.1.eigenvalues i)⁻¹)).PosSemidef := by
    constructor
    · exact isHermitian_diagonal_iff.mpr (fun _ => star_trivial _)
    · intro x
      simp only [star_trivial, mulVec_diagonal, dotProduct]
      apply Finset.sum_nonneg
      intro i _
      have hi := inv_nonneg.mpr (hG.eigenvalues_nonneg i)
      nlinarith [sq_nonneg (x i)]
  simpa only [gramInverse, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same (hG.1.eigenvectorUnitary : Mat d)

theorem gram_inverse_reflexive {d : ℕ} (G : Mat d) (hG : G.IsHermitian) :
    gramInverse G hG * G * gramInverse G hG = gramInverse G hG := by
  conv_lhs => arg 1; arg 2; rw [gram_spectral G hG]
  rw [gramInverse, frame_product _ (gram_frame_orthogonal G hG),
    frame_product _ (gram_frame_orthogonal G hG)]
  have he : (fun i => (hG.eigenvalues i)⁻¹ * hG.eigenvalues i * (hG.eigenvalues i)⁻¹) =
      fun i => (hG.eigenvalues i)⁻¹ := by
    funext i
    by_cases h : hG.eigenvalues i = 0
    · simp [h]
    · simp [h]
  rw [he]

theorem gram_reflexive_inverse {d : ℕ} (G : Mat d) (hG : G.IsHermitian) :
    G * gramInverse G hG * G = G := by
  conv_lhs => arg 1; arg 1; rw [gram_spectral G hG]
  conv_lhs => arg 2; rw [gram_spectral G hG]
  rw [gramInverse, frame_product _ (gram_frame_orthogonal G hG),
    frame_product _ (gram_frame_orthogonal G hG)]
  have he : (fun i => hG.eigenvalues i * (hG.eigenvalues i)⁻¹ * hG.eigenvalues i) =
      fun i => hG.eigenvalues i := by
    funext i
    by_cases h : hG.eigenvalues i = 0
    · simp [h]
    · simp [h]
  rw [he]
  exact (gram_spectral G hG).symm

theorem gram_inverse_trace_bound {d : ℕ} (G : Mat d) (hG : G.IsHermitian) :
    Matrix.trace (gramInverse G hG * G) ≤ (d : ℝ) := by
  conv_lhs => arg 1; arg 2; rw [gram_spectral G hG]
  rw [gramInverse, frame_product _ (gram_frame_orthogonal G hG),
    Matrix.trace_mul_cycle, gram_frame_orthogonal, Matrix.one_mul, Matrix.trace_diagonal]
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : hG.eigenvalues i = 0
      · simp [h]
      · simp [h]
    _ = _ := by simp

theorem hermitian_pairing {d : ℕ} (G : Mat d) (hG : G.IsHermitian) (x y : Vec d) :
    x ⬝ᵥ (G *ᵥ y) = y ⬝ᵥ (G *ᵥ x) := by
  have hs : Gᵀ = G := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hG
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, dotProduct_comm]

theorem semidefinite_cauchy {d : ℕ} (G : Mat d) (hG : G.PosSemidef) (x y : Vec d) :
    (x ⬝ᵥ (G *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (G *ᵥ x)) * (y ⬝ᵥ (G *ᵥ y)) := by
  have hquad (t : ℝ) : 0 ≤ (x ⬝ᵥ (G *ᵥ x)) * (t * t) +
      (2 * (x ⬝ᵥ (G *ᵥ y))) * t + (y ⬝ᵥ (G *ᵥ y)) := by
    have hp := hG.2 (t • x + y)
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hp
    rw [hermitian_pairing G hG.1 y x] at hp
    nlinarith [hp]
  have h := discrim_le_zero hquad
  dsimp [discrim] at h
  nlinarith

theorem gram_inverse_pairing {d : ℕ} (G : Mat d) (hG : G.PosSemidef) (y x : Vec d)
    (hy : G *ᵥ (gramInverse G hG.1 *ᵥ y) = y) :
    (y ⬝ᵥ x) ^ 2 ≤ (y ⬝ᵥ (gramInverse G hG.1 *ᵥ y)) * (x ⬝ᵥ (G *ᵥ x)) := by
  have h := semidefinite_cauchy G hG (gramInverse G hG.1 *ᵥ y) x
  rw [hermitian_pairing G hG.1 _ x, hy] at h
  simpa only [dotProduct_comm] using h

theorem kernel_projection_identity {m d : ℕ} (G : Mat d) (hG : G.IsHermitian)
    (C : Matrix (Fin m) (Fin d) ℝ)
    (hker : ∀ x : Vec d, G *ᵥ x = 0 → C *ᵥ x = 0) :
    C = C * gramInverse G hG * G := by
  have he (x : Vec d) : C *ᵥ x = (C * gramInverse G hG * G) *ᵥ x := by
    have hz : G *ᵥ (x - gramInverse G hG *ᵥ (G *ᵥ x)) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        gram_reflexive_inverse, sub_self]
    have hc := hker _ hz
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hc
    exact sub_eq_zero.mp hc
  ext i j
  have h := congrFun (he (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one] using h

noncomputable def referenceGram {I : Type*} [Fintype I] {d : ℕ} (v : I → Vec d) : Mat d :=
  ∑ j, vecMulVec (v j) (v j)

noncomputable def referenceCross {I : Type*} [Fintype I] {m d : ℕ}
    (z : I → Vec m) (v : I → Vec d) : Matrix (Fin m) (Fin d) ℝ :=
  ∑ j, vecMulVec (z j) (v j)

theorem cross_action {I : Type*} [Fintype I] {m d : ℕ}
    (z : I → Vec m) (v : I → Vec d) (x : Vec d) :
    referenceCross z v *ᵥ x = ∑ j, (v j ⬝ᵥ x) • z j := by
  classical
  simp only [referenceCross, Matrix.sum_mulVec]
  apply Finset.sum_congr rfl
  intro j _
  ext i
  change (∑ k, z j i * v j k * x k) = (∑ k, v j k * x k) * z j i
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem reference_gram_quadratic {I : Type*} [Fintype I] {d : ℕ}
    (v : I → Vec d) (x : Vec d) :
    x ⬝ᵥ (referenceGram v *ᵥ x) = ∑ j, (v j ⬝ᵥ x) ^ 2 := by
  change x ⬝ᵥ (referenceCross v v *ᵥ x) = _
  rw [cross_action, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [dotProduct_smul, dotProduct_comm x (v j)]
  simp only [smul_eq_mul]
  ring

theorem reference_gram_positive {I : Type*} [Fintype I] {d : ℕ} (v : I → Vec d) :
    (referenceGram v).PosSemidef := by
  constructor
  · ext i k
    simp [referenceGram, Matrix.conjTranspose, Matrix.sum_apply, Matrix.vecMulVec, mul_comm]
  · intro x
    simp only [star_trivial, reference_gram_quadratic]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem reference_cross_kernel {I : Type*} [Fintype I] {m d : ℕ}
    (z : I → Vec m) (v : I → Vec d) (x : Vec d) (hx : referenceGram v *ᵥ x = 0) :
    referenceCross z v *ᵥ x = 0 := by
  have hs : ∑ j, (v j ⬝ᵥ x) ^ 2 = 0 := by
    rw [← reference_gram_quadratic, hx, dotProduct_zero]
  have hz (j : I) : v j ⬝ᵥ x = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j ⬝ᵥ x))).mp hs j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp h
  rw [cross_action]
  simp only [hz, zero_smul, Finset.sum_const_zero]

theorem reference_cross_projection {I : Type*} [Fintype I] {m d : ℕ}
    (z : I → Vec m) (v : I → Vec d) :
    referenceCross z v = referenceCross z v * gramInverse (referenceGram v)
      (reference_gram_positive v).1 * referenceGram v := by
  exact kernel_projection_identity _ _ _ (reference_cross_kernel z v)

theorem gram_inverse_commutes {d : ℕ} (G : Mat d) (hG : G.IsHermitian) :
    G * gramInverse G hG = gramInverse G hG * G := by
  conv_lhs => arg 1; rw [gram_spectral G hG]
  conv_rhs => arg 2; rw [gram_spectral G hG]
  rw [gramInverse, frame_product _ (gram_frame_orthogonal G hG),
    frame_product _ (gram_frame_orthogonal G hG)]
  have he : (fun i => hG.eigenvalues i * (hG.eigenvalues i)⁻¹) =
      (fun i => (hG.eigenvalues i)⁻¹ * hG.eigenvalues i) := by
    funext i
    exact mul_comm _ _
  rw [he]

theorem gram_inverse_transpose {d : ℕ} (G : Mat d) (hG : G.PosSemidef) :
    (gramInverse G hG.1)ᵀ = gramInverse G hG.1 := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose] using (gram_inverse_positive G hG).1

theorem kernel_projected_row {m d : ℕ} (G : Mat d) (hG : G.PosSemidef)
    (C : Matrix (Fin m) (Fin d) ℝ) (hC : C = C * gramInverse G hG.1 * G) (r : Fin m) :
    G *ᵥ (gramInverse G hG.1 *ᵥ (fun j => C r j)) = fun j => C r j := by
  have hs : Gᵀ = G := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hG.1
  have ht := congrArg Matrix.transpose hC
  simp only [Matrix.transpose_mul, hs, gram_inverse_transpose G hG] at ht
  have h := congrArg (fun A : Matrix (Fin d) (Fin m) ℝ => A *ᵥ Pi.single r 1) ht
  simpa only [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.transpose_apply] using h.symm

theorem trace_cross_quadratic {m d : ℕ} (C : Matrix (Fin m) (Fin d) ℝ) (P : Mat d) :
    Matrix.trace (C * P * Cᵀ) = ∑ r, (fun j => C r j) ⬝ᵥ (P *ᵥ (fun j => C r j)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gram_dual_energy_bound {m d : ℕ} (G : Mat d) (hG : G.PosSemidef)
    (C : Matrix (Fin m) (Fin d) ℝ) (hC : C = C * gramInverse G hG.1 * G) (x : Vec d) :
    (∑ r, (C *ᵥ x) r ^ 2) ≤ Matrix.trace (C * gramInverse G hG.1 * Cᵀ) *
      (x ⬝ᵥ (G *ᵥ x)) := by
  rw [trace_cross_quadratic, Finset.sum_mul]
  exact Finset.sum_le_sum fun r _ =>
    gram_inverse_pairing G hG (fun j => C r j) x (kernel_projected_row G hG C hC r)

theorem reference_dual_energy_bound {I : Type*} [Fintype I] {m d : ℕ}
    (z : I → Vec m) (v : I → Vec d) (x : Vec d) :
    (∑ r, (referenceCross z v *ᵥ x) r ^ 2) ≤
      Matrix.trace (referenceCross z v * gramInverse (referenceGram v)
        (reference_gram_positive v).1 * (referenceCross z v)ᵀ) *
      (x ⬝ᵥ (referenceGram v *ᵥ x)) := by
  exact gram_dual_energy_bound _ (reference_gram_positive v) _ (reference_cross_projection z v) x

theorem trace_mixed_diagonal {d : ℕ} (Q A : Mat d) (v : Vec d) :
    Matrix.trace ((Q * diagonal v * Qᵀ) * A) = ∑ i, v i * (Qᵀ * A * Q) i i := by
  calc
    _ = Matrix.trace (Q * (diagonal v * (Qᵀ * A))) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((diagonal v * (Qᵀ * A)) * Q) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (diagonal v * (Qᵀ * A * Q)) := by simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]

theorem congruence_pairing {d : ℕ} (Q A : Mat d) (x y : Vec d) :
    x ⬝ᵥ ((Qᵀ * A * Q) *ᵥ y) = (Q *ᵥ x) ⬝ᵥ (A *ᵥ (Q *ᵥ y)) := by
  simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem trace_quadratic_mono {d : ℕ} (P A B : Mat d) (hP : P.PosSemidef)
    (hAB : ∀ x : Vec d, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) :
    Matrix.trace (P * A) ≤ Matrix.trace (P * B) := by
  conv_lhs => arg 1; arg 1; rw [gram_spectral P hP.1]
  conv_rhs => arg 1; arg 1; rw [gram_spectral P hP.1]
  rw [trace_mixed_diagonal, trace_mixed_diagonal]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hP.eigenvalues_nonneg i)
  have h := hAB ((hP.1.eigenvectorUnitary : Mat d) *ᵥ Pi.single i 1)
  rw [← congruence_pairing, ← congruence_pairing] at h
  simpa only [Matrix.mulVec_single_one, single_one_dotProduct] using h

theorem gram_covariance_trace_bound {d : ℕ} (G B : Mat d) (hG : G.PosSemidef)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hcov : ∀ x : Vec d, x ⬝ᵥ (B *ᵥ x) ≤ κ * (x ⬝ᵥ (G *ᵥ x))) :
    Matrix.trace (gramInverse G hG.1 * B) ≤ κ * (d : ℝ) := by
  have h := trace_quadratic_mono (gramInverse G hG.1) B (κ • G)
    (gram_inverse_positive G hG) (fun x => by
      simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hcov x)
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (gram_inverse_trace_bound G hG.1) hκ)

theorem gram_dual_energy_nonnegative {m d : ℕ} (G : Mat d) (hG : G.PosSemidef)
    (C : Matrix (Fin m) (Fin d) ℝ) :
    0 ≤ Matrix.trace (C * gramInverse G hG.1 * Cᵀ) := by
  rw [trace_cross_quadratic]
  exact Finset.sum_nonneg fun r _ => by
    simpa only [star_trivial] using (gram_inverse_positive G hG).2 (fun j => C r j)

theorem reference_dual_energy_upper {I : Type*} [Fintype I] {m d : ℕ}
    (z : I → Vec m) (v : I → Vec d) :
    Matrix.trace (referenceCross z v * gramInverse (referenceGram v)
      (reference_gram_positive v).1 * (referenceCross z v)ᵀ) ≤ ∑ j, ∑ r, (z j r) ^ 2 := by
  let C := referenceCross z v
  let P := gramInverse (referenceGram v) (reference_gram_positive v).1
  have hbound (r : Fin m) : (fun i => C r i) ⬝ᵥ (P *ᵥ (fun i => C r i)) ≤ ∑ j, z j r ^ 2 := by
    let x := P *ᵥ (fun i => C r i)
    let a := (fun i => C r i) ⬝ᵥ x
    have he : x ⬝ᵥ (referenceGram v *ᵥ x) = a := by
      rw [kernel_projected_row _ (reference_gram_positive v) C (reference_cross_projection z v) r]
      exact dotProduct_comm _ _
    have he' : a = ∑ j, (v j ⬝ᵥ x) * z j r := by
      change (C *ᵥ x) r = _
      rw [show C = referenceCross z v from rfl, cross_action]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => v j ⬝ᵥ x) (fun j => z j r)
    rw [← he', ← reference_gram_quadratic, he] at hcs
    have ha : 0 ≤ a := by
      simpa only [P, a, x, star_trivial] using
        (gram_inverse_positive (referenceGram v) (reference_gram_positive v)).2 (fun i => C r i)
    by_cases hzero : a = 0
    · change a ≤ _
      rw [hzero]
      exact Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg (z j r))
    · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hzero)
      nlinarith
  rw [trace_cross_quadratic]
  calc
    _ ≤ ∑ r, ∑ j, z j r ^ 2 := Finset.sum_le_sum fun r _ => hbound r
    _ = _ := Finset.sum_comm

end GramCov
