import Paper.AnalyticInterpolation
import Paper.CauchyBinet
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
namespace GramCov
open Matrix Polynomial Complex
open scoped BigOperators

/-- The actual weighted normal matrix is `weightedAdjoint V a * V`. -/
def weightedAdjoint {n α : Type*} (V : Matrix α n ℂ) (a : α → ℝ) : Matrix n α ℂ :=
  fun i j => (a j:ℂ) * star (V j i)

def samplingWeight {n α : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix α n ℂ) (a : α → ℝ) (f : n → α) : ℝ :=
  (∏ i, a (f i)) * Complex.normSq (V.submatrix f id).det

theorem sampling_weight_nonneg {n α : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix α n ℂ) (a : α → ℝ) (ha : ∀ j, 0 ≤ a j) (f : n → α) :
    0 ≤ samplingWeight V a f := by
  exact mul_nonneg (Finset.prod_nonneg (fun i _ => ha (f i))) (Complex.normSq_nonneg _)

theorem weighted_minor {n α : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix α n ℂ) (a : α → ℝ) (f : n → α) :
    ((weightedAdjoint V a).submatrix id f).det =
      (∏ i, (a (f i):ℂ)) * star (V.submatrix f id).det := by
  have hm : (weightedAdjoint V a).submatrix id f =
      fun i j => (a (f j):ℂ) * ((V.submatrix f id)ᴴ) i j := rfl
  rw [hm]
  exact (Matrix.det_mul_row (fun i => (a (f i):ℂ)) (V.submatrix f id)ᴴ).trans
    (by rw [Matrix.det_conjTranspose])

theorem sampling_weight_identity {n α : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix α n ℂ) (a : α → ℝ) (f : n → α) :
    ((samplingWeight V a f):ℂ) =
      ((weightedAdjoint V a).submatrix id f).det * (V.submatrix f id).det := by
  rw [weighted_minor, samplingWeight, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.normSq_eq_conj_mul_self]
  change _ * (star _ * _) = _ * star _ * _
  ring

theorem weighted_gram_determinant {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] (V : Matrix α n ℂ) (a : α → ℝ) :
    ((∑ f : n → α, samplingWeight V a f : ℝ):ℂ) =
      ((Fintype.card n).factorial:ℂ) * (weightedAdjoint V a * V).det := by
  rw [Complex.ofReal_sum]
  simp_rw [sampling_weight_identity]
  exact ordered_cauchy_binet (weightedAdjoint V a) V

theorem local_cramer_identity {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℂ) (b c : n → ℂ) (hc : V *ᵥ c = b) (j : n) :
    (V.updateCol j b).det = V.det * c j := by
  rw [← Matrix.cramer_apply, ← hc, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

theorem weighted_cramer_sampling {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] (V : Matrix α n ℂ) (a : α → ℝ) (b : α → ℂ)
    (c : (n → α) → n → ℂ)
    (hc : ∀ f, (V.submatrix f id).det ≠ 0 →
      (V.submatrix f id) *ᵥ c f = b ∘ f) (j : n) :
    (∑ f : n → α, (samplingWeight V a f:ℂ) * c f j) =
      ((Fintype.card n).factorial:ℂ) *
        ((weightedAdjoint V a * V).updateCol j (weightedAdjoint V a *ᵥ b)).det := by
  classical
  rw [← Matrix.mul_updateCol]
  rw [← ordered_cauchy_binet]
  apply Finset.sum_congr rfl
  intro f hf
  have hsub : ((V.updateCol j b).submatrix f id) =
      (V.submatrix f id).updateCol j (b ∘ f) := by
    ext i k
    simp [Matrix.updateCol_apply]
  rw [hsub]
  by_cases hd : (V.submatrix f id).det = 0
  · simp [samplingWeight, weighted_minor, hd]
  · rw [local_cramer_identity _ _ _ (hc f hd), sampling_weight_identity]
    ring

theorem weighted_regression_sampling {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] (V : Matrix α n ℂ) (a : α → ℝ) (b : α → ℂ)
    (hW : (weightedAdjoint V a * V).det ≠ 0)
    (c : (n → α) → n → ℂ)
    (hc : ∀ f, (V.submatrix f id).det ≠ 0 →
      (V.submatrix f id) *ᵥ c f = b ∘ f) (j : n) :
    ((∑ f : n → α, samplingWeight V a f : ℝ):ℂ) *
        ((weightedAdjoint V a * V)⁻¹ *ᵥ (weightedAdjoint V a *ᵥ b)) j =
      ∑ f : n → α, (samplingWeight V a f:ℂ) * c f j := by
  rw [weighted_gram_determinant, weighted_cramer_sampling V a b c hc j, mul_assoc]
  congr 1
  have hc0 := congrArg (fun v => v j)
    (Matrix.det_smul_inv_mulVec_eq_cramer (weightedAdjoint V a * V)
      (weightedAdjoint V a *ᵥ b) (isUnit_iff_ne_zero.mpr hW))
  simpa only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] using hc0

theorem weighted_regression_norm_le {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] (V : Matrix α n ℂ) (a : α → ℝ) (ha : ∀ j, 0 ≤ a j) (b : α → ℂ)
    (hW : (weightedAdjoint V a * V).det ≠ 0)
    (c : (n → α) → n → ℂ)
    (hc : ∀ f, (V.submatrix f id).det ≠ 0 →
      (V.submatrix f id) *ᵥ c f = b ∘ f)
    (K : ℝ) (hK : ∀ f, (V.submatrix f id).det ≠ 0 → ∀ j, ‖c f j‖ ≤ K) (j : n) :
    ‖((weightedAdjoint V a * V)⁻¹ *ᵥ (weightedAdjoint V a *ᵥ b)) j‖ ≤ K := by
  let S : ℝ := ∑ f : n → α, samplingWeight V a f
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun f _ => sampling_weight_nonneg V a ha f)
  have hS : 0 < S := by
    apply lt_of_le_of_ne hS0
    intro he
    have hh := weighted_gram_determinant V a
    have hfac : ((Fintype.card n).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have he0 : S = 0 := he.symm
    change (S:ℂ) = _ at hh
    rw [he0, Complex.ofReal_zero] at hh
    exact (mul_ne_zero hfac hW) hh.symm
  have hb : ‖∑ f : n → α, (samplingWeight V a f:ℂ) * c f j‖ ≤ S*K := by
    calc
      _ ≤ ∑ f : n → α, ‖(samplingWeight V a f:ℂ) * c f j‖ := norm_sum_le _ _
      _ ≤ ∑ f : n → α, samplingWeight V a f * K := by
        apply Finset.sum_le_sum
        intro f hf
        by_cases hd : (V.submatrix f id).det = 0
        · simp [samplingWeight, hd]
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sampling_weight_nonneg V a ha f)]
          exact mul_le_mul_of_nonneg_left (hK f hd j) (sampling_weight_nonneg V a ha f)
      _ = S*K := by rw [← Finset.sum_mul]
  rw [← weighted_regression_sampling V a b hW c hc j, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hS.le] at hb
  exact (mul_le_mul_iff_right₀ hS).mp (by simpa only [mul_comm] using hb)

noncomputable def sampleNodes {d : ℕ} {α : Type*} (z : α → ℂ) (f : Fin d → α) : Finset ℂ :=
  Finset.univ.image (z ∘ f)

noncomputable def samplePolynomial {d : ℕ} {α : Type*} (z : α → ℂ) (T : ℂ → ℂ)
    (f : Fin d → α) : ℂ[X] := Lagrange.interpolate (sampleNodes z f) id T

theorem nonsingular_design_nodes {d : ℕ} {α : Type*} (z : α → ℂ) (f : Fin d → α)
    (hV : Matrix.det (fun i j : Fin d => z (f i)^(j:ℕ)) ≠ 0) :
    Function.Injective (z ∘ f) ∧ (sampleNodes z f).card = d := by
  classical
  have hinj : Function.Injective (z ∘ f) := by
    intro i j hij
    by_contra hne
    apply hV
    apply Matrix.det_zero_of_row_eq hne
    funext k
    change z (f i)^_ = z (f j)^_
    rw [show z (f i) = z (f j) from hij]
  exact ⟨hinj, by simp [sampleNodes, Finset.card_image_of_injective _ hinj]⟩

theorem sample_polynomial_fits {d : ℕ} {α : Type*} (z : α → ℂ) (T : ℂ → ℂ)
    (f : Fin d → α)
    (hV : Matrix.det (fun i j : Fin d => z (f i)^(j:ℕ)) ≠ 0) :
    (fun i j : Fin d => z (f i)^(j:ℕ)) *ᵥ (fun j => (samplePolynomial z T f).coeff j) =
      T ∘ z ∘ f := by
  classical
  obtain ⟨hinj, hcard⟩ := nonsingular_design_nodes z f hV
  have hdeg : (samplePolynomial z T f).degree < (d:WithBot ℕ) := by
    simpa only [hcard] using Lagrange.degree_interpolate_lt (s := sampleNodes z f) T Function.injective_id.injOn
  ext i
  change (∑ j : Fin d, z (f i)^(j:ℕ) * (samplePolynomial z T f).coeff j) = T (z (f i))
  have he := Polynomial.eval_eq_sum_degreeLTEquiv (Polynomial.mem_degreeLT.mpr hdeg) (z (f i))
  change (samplePolynomial z T f).eval (z (f i)) =
    ∑ j : Fin d, (samplePolynomial z T f).coeff j * z (f i)^(j:ℕ) at he
  rw [Finset.sum_congr rfl (fun j _ => mul_comm _ _), ← he]
  have hmem : z (f i) ∈ sampleNodes z f := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  simpa only [id_eq] using Lagrange.eval_interpolate_at_node T Function.injective_id.injOn hmem

def powerDesign {α : Type*} (z : α → ℂ) (d : ℕ) : Matrix α (Fin d) ℂ :=
  fun i j => z i^(j:ℕ)

theorem atomic_analytic_regression_coeff_bound {d : ℕ} {α : Type*} [Fintype α]
    (z : α → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (a : α → ℝ) (ha : ∀ i, 0 ≤ a i)
    (T : ℂ → ℂ) (R r : ℝ) (hr : 1 < r) (hrR : r < R)
    (hT : DifferentiableOn ℂ T (Metric.ball 0 R))
    (B : ℝ) (hB : 0 ≤ B) (hTB : ∀ ζ ∈ Metric.sphere (0:ℂ) r, ‖T ζ‖ ≤ B)
    (hW : (weightedAdjoint (powerDesign z d) a * powerDesign z d).det ≠ 0)
    (j : Fin d) :
    ‖((weightedAdjoint (powerDesign z d) a * powerDesign z d)⁻¹ *ᵥ
      (weightedAdjoint (powerDesign z d) a *ᵥ (T ∘ z))) j‖ ≤
        r * (B * ((((d+1:ℕ):ℝ) * r^d * 2^d) / (r-1)^d)) := by
  classical
  apply weighted_regression_norm_le (powerDesign z d) a ha (T ∘ z) hW
    (fun f j => (samplePolynomial z T f).coeff j)
  · intro f hf
    exact sample_polynomial_fits z T f hf
  · intro f hf j
    obtain ⟨hinj, hcard⟩ := nonsingular_design_nodes z f hf
    have hs : ∀ w ∈ sampleNodes z f, ‖w‖ ≤ 1 := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      exact hz (f i)
    have hb := analytic_interpolant_coeff_uniform (sampleNodes z f) hs T R r hr hrR hT
      B hB hTB (j:ℕ)
    simpa only [samplePolynomial, hcard] using hb

theorem weighted_cramer_norm_le {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] (V : Matrix α n ℂ) (a : α → ℝ) (ha : ∀ j, 0 ≤ a j) (b : α → ℂ)
    (c : (n → α) → n → ℂ)
    (hc : ∀ f, (V.submatrix f id).det ≠ 0 → (V.submatrix f id) *ᵥ c f = b ∘ f)
    (K : ℝ) (hK : ∀ f, (V.submatrix f id).det ≠ 0 → ∀ j, ‖c f j‖ ≤ K) (j : n) :
    ‖((weightedAdjoint V a * V).updateCol j (weightedAdjoint V a *ᵥ b)).det‖ ≤
      K * ‖(weightedAdjoint V a * V).det‖ := by
  have hS : 0 ≤ ∑ f : n → α, samplingWeight V a f :=
    Finset.sum_nonneg (fun f _ => sampling_weight_nonneg V a ha f)
  have hb : ‖∑ f : n → α, (samplingWeight V a f:ℂ) * c f j‖ ≤
      (∑ f : n → α, samplingWeight V a f)*K := by
    calc
      _ ≤ ∑ f : n → α, ‖(samplingWeight V a f:ℂ) * c f j‖ := norm_sum_le _ _
      _ ≤ ∑ f : n → α, samplingWeight V a f * K := by
        apply Finset.sum_le_sum
        intro f hf
        by_cases hd : (V.submatrix f id).det = 0
        · simp [samplingWeight, hd]
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sampling_weight_nonneg V a ha f)]
          exact mul_le_mul_of_nonneg_left (hK f hd j) (sampling_weight_nonneg V a ha f)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hm := congrArg norm (weighted_gram_determinant V a)
  simp only [Complex.norm_real, Real.norm_of_nonneg hS, norm_mul] at hm
  rw [weighted_cramer_sampling V a b c hc j, norm_mul, hm] at hb
  have hfac : 0 < ‖((Fintype.card n).factorial:ℂ)‖ := by
    apply norm_pos_iff.mpr
    exact_mod_cast Nat.factorial_ne_zero _
  exact (mul_le_mul_iff_right₀ hfac).mp (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hb)

theorem atomic_analytic_cramer_bound {d : ℕ} {α : Type*} [Fintype α]
    (z : α → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (a : α → ℝ) (ha : ∀ i, 0 ≤ a i)
    (T : ℂ → ℂ) (R r : ℝ) (hr : 1 < r) (hrR : r < R)
    (hT : DifferentiableOn ℂ T (Metric.ball 0 R))
    (B : ℝ) (hB : 0 ≤ B) (hTB : ∀ ζ ∈ Metric.sphere (0:ℂ) r, ‖T ζ‖ ≤ B)
    (j : Fin d) :
    ‖((weightedAdjoint (powerDesign z d) a * powerDesign z d).updateCol j
      (weightedAdjoint (powerDesign z d) a *ᵥ (T ∘ z))).det‖ ≤
        (r * (B * ((((d+1:ℕ):ℝ) * r^d * 2^d) / (r-1)^d))) *
          ‖(weightedAdjoint (powerDesign z d) a * powerDesign z d).det‖ := by
  classical
  apply weighted_cramer_norm_le (powerDesign z d) a ha (T ∘ z)
    (fun f j => (samplePolynomial z T f).coeff j)
  · intro f hf
    exact sample_polynomial_fits z T f hf
  · intro f hf j
    obtain ⟨hinj, hcard⟩ := nonsingular_design_nodes z f hf
    have hs : ∀ w ∈ sampleNodes z f, ‖w‖ ≤ 1 := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      exact hz (f i)
    have hb := analytic_interpolant_coeff_uniform (sampleNodes z f) hs T R r hr hrR hT
      B hB hTB (j:ℕ)
    simpa only [samplePolynomial, hcard] using hb

end GramCov
