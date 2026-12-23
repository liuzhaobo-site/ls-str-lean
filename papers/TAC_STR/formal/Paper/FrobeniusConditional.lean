import Paper.ConditionalTrace

set_option autoImplicit false

namespace GramCov
open Matrix RLS MeasureTheory
open scoped ProbabilityTheory

theorem frobenius_trace {a b : ℕ} (T : Matrix (Fin a) (Fin b) ℝ) :
    Matrix.trace (T * Tᵀ) = ∑ i, ∑ j, T i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

theorem trace_sandwich_cycle {a b d : ℕ} (R : Matrix (Fin a) (Fin d) ℝ)
    (C : Matrix (Fin b) (Fin d) ℝ) :
    Matrix.trace ((R * Cᵀ) * (R * Cᵀ)ᵀ) = Matrix.trace ((Rᵀ * R) * (Cᵀ * C)) := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    _ = Matrix.trace ((R * (Cᵀ * C)) * Rᵀ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_cycle]

theorem transpose_square_positive {a d : ℕ} (R : Matrix (Fin a) (Fin d) ℝ) :
    (Rᵀ * R).PosSemidef := by
  constructor
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_transpose_mul_self R
  · intro x
    rw [star_trivial, cross_gram_quadratic]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem conditional_frobenius_covariance {Ω : Type*}
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {a b d : ℕ} (R : Ω → Matrix (Fin a) (Fin d) ℝ)
    (C : Ω → Matrix (Fin b) (Fin d) ℝ) (G : Ω → Mat d) (κ : ℝ)
    (hR : ∀ i j, StronglyMeasurable[m] (fun ω => R ω i j))
    (hRb : ∀ i j, ∃ D, ∀ ω, ‖R ω i j‖ ≤ D)
    (hC : ∀ r j, MemLp (fun ω => C ω r j) 2 μ)
    (hcov : ∀ᵐ ω ∂μ, ∀ x : Vec d,
      x ⬝ᵥ (conditionalMatrix m μ (fun ω => (C ω)ᵀ * C ω) ω *ᵥ x) ≤
        κ * (x ⬝ᵥ (G ω *ᵥ x))) :
    μ[fun ω => ∑ i, ∑ r, (R ω * (C ω)ᵀ) i r ^ 2 | m] ≤ᵐ[μ]
      fun ω => κ * Matrix.trace (R ω * G ω * (R ω)ᵀ) := by
  let P := fun ω => (R ω)ᵀ * R ω
  let A := fun ω => (C ω)ᵀ * C ω
  let T := fun ω => R ω * (C ω)ᵀ
  have hP (i j : Fin d) : StronglyMeasurable[m] (fun ω => P ω i j) := by
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.stronglyMeasurable_fun_sum _ fun r _ => (hR r i).mul (hR r j)
  have hA (i j : Fin d) : Integrable (fun ω => A ω i j) μ := by
    simpa only [A, Matrix.mul_apply, Matrix.transpose_apply] using
      integrable_finset_sum Finset.univ fun r _ => (hC r i).integrable_mul (hC r j)
  have hT (i : Fin a) (r : Fin b) : MemLp (fun ω => T ω i r) 2 μ := by
    have hprod (j : Fin d) : MemLp (fun ω => R ω i j * C ω r j) 2 μ := by
      obtain ⟨D, hD⟩ := hRb i j
      exact (hC r j).mul' (r := 2) (memLp_top_of_bound
        ((hR i j).mono hm).aestronglyMeasurable D (Filter.Eventually.of_forall hD))
    simpa only [T, Matrix.mul_apply, Matrix.transpose_apply] using
      memLp_finset_sum Finset.univ fun j _ => hprod j
  have hi : Integrable (fun ω => ∑ i, ∑ r, T ω i r ^ 2) μ := by
    apply integrable_finset_sum
    intro i _
    apply integrable_finset_sum
    intro r _
    simpa only [sq] using (hT i r).integrable_mul (hT i r)
  have he (ω : Ω) : Matrix.trace (P ω * A ω) = ∑ i, ∑ r, T ω i r ^ 2 := by
    rw [← trace_sandwich_cycle, frobenius_trace]
  have hi' : Integrable (fun ω => Matrix.trace (P ω * A ω)) μ :=
    hi.congr (Filter.Eventually.of_forall fun ω => (he ω).symm)
  have hce := conditional_random_trace m μ hm P A hP hA hi'
  have he' : (fun ω => ∑ i, ∑ r, T ω i r ^ 2) = fun ω => Matrix.trace (P ω * A ω) := by
    funext ω
    exact (he ω).symm
  change μ[fun ω => ∑ i, ∑ r, T ω i r ^ 2 | m] ≤ᵐ[μ] _
  rw [he']
  filter_upwards [hce, hcov] with ω hce hcov
  rw [hce]
  have h := trace_quadratic_mono (P ω) (conditionalMatrix m μ A ω) (κ • G ω)
    (transpose_square_positive (R ω)) (fun x => by
      simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hcov x)
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
  have heq : Matrix.trace (P ω * G ω) = Matrix.trace (R ω * G ω * (R ω)ᵀ) := by
    exact (Matrix.trace_mul_cycle (R ω) (G ω) (R ω)ᵀ).symm
  rwa [heq] at h

end GramCov
