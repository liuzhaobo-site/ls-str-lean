import Paper.NoiseRecursion
import Paper.StableSpectrum

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory
open scoped ProbabilityTheory

theorem stable_noise_covariance_bounds {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (variance : ℝ) (hvar0 : 0 < variance)
    (hw : ∀ i, StronglyMeasurable[ℱ (i + 1)] (w i))
    (hmean : ∀ i, μ[w i | ℱ i] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ i, μ[fun ω => w i ω * w i ω | ℱ i] =ᵐ[μ] fun _ => variance)
    {b d : ℕ} (F : Mat b) (c : Vec b)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ)) < 1)
    (n : ℕ) (v : Fin n → Ω → Vec d)
    (hv : ∀ j i, StronglyMeasurable[ℱ 0] (fun ω => v j ω i))
    (hvb : ∀ j i, ∃ D, ∀ ω, ‖v j ω i‖ ≤ D) :
    let C := fun ω => referenceCross (fun j => linearNoiseRun F c w j.val ω) (fun j => v j ω)
    let G := fun ω => referenceGram (fun j => v j ω)
    let κ := variance * ∑ r, (∑' j, |((F ^ j) *ᵥ c) r|) ^ 2
    (∀ᵐ ω ∂μ, ∀ x : Vec d, x ⬝ᵥ (conditionalMatrix (ℱ 0) μ (fun ω => (C ω)ᵀ * C ω) ω *ᵥ x) ≤
      κ * (x ⬝ᵥ (G ω *ᵥ x))) ∧
    (μ[fun ω => Matrix.trace (C ω * gramInverse (G ω)
      (reference_gram_positive (fun j => v j ω)).1 * (C ω)ᵀ) | ℱ 0] ≤ᵐ[μ]
      fun _ => κ * (d : ℝ)) := by
  exact actual_noise_covariance_bounds μ ℱ w variance hvar0 hw hmean hvar F c
    (stable_matrix_impulse_summable F c hF) n v hv hvb

theorem initial_reference_response_measurable {Ω : Type*} (m : MeasurableSpace Ω)
    {b : ℕ} (F : Mat b) (c : Vec b) (u : ℕ → Ω → ℝ)
    (hu : ∀ n, StronglyMeasurable[m] (u n)) (n : ℕ) :
    ∀ r, StronglyMeasurable[m] (fun ω => linearNoiseRun F c u n ω r) := by
  intro r
  have he : (fun ω => linearNoiseRun F c u n ω r) =
      fun ω => ∑ i ∈ Finset.range n, u i ω * ((F^(n-(i+1))) *ᵥ c) r := by
    funext ω
    rw [linear_noise_prefix]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  exact Finset.stronglyMeasurable_fun_sum _ (fun i _ => (hu i).mul_const _)

theorem initial_reference_response_bounded {Ω : Type*} {b : ℕ}
    (F : Mat b) (c : Vec b) (u : ℕ → Ω → ℝ) (B : Ω → ℝ)
    (hB : ∀ ω, 0 ≤ B ω) (hu : ∀ i ω, |u i ω| ≤ B ω)
    (hc : ∀ r, Summable (fun j => |((F ^ j) *ᵥ c) r|)) (n : ℕ) (ω : Ω) (r : Fin b) :
    |linearNoiseRun F c u n ω r| ≤ B ω * ∑' j, |((F ^ j) *ᵥ c) r| := by
  classical
  rw [linear_noise_prefix]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hinj : Set.InjOn (fun i : ℕ => n - (i+1)) (Finset.range n) := by
    intro i hi j hj he
    dsimp at he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    omega
  calc
    _ ≤ ∑ i ∈ Finset.range n, |u i ω * ((F ^ (n - (i+1))) *ᵥ c) r| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n, B ω * |((F ^ (n - (i+1))) *ᵥ c) r| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hu i ω) (abs_nonneg _)
    _ = B ω * ∑ i ∈ Finset.range n, |((F ^ (n - (i+1))) *ᵥ c) r| := by
      rw [Finset.mul_sum]
    _ ≤ B ω * ∑' j, |((F ^ j) *ᵥ c) r| := by
      apply mul_le_mul_of_nonneg_left _ (hB ω)
      rw [← Finset.sum_image (f := fun j : ℕ => |((F ^ j) *ᵥ c) r|)
        (g := fun i : ℕ => n - (i+1)) hinj]
      exact (hc r).sum_le_tsum _ (fun j _ => abs_nonneg _)

theorem stable_reference_response_bounded {Ω : Type*} {b : ℕ}
    (F : Mat b) (c : Vec b) (u : ℕ → Ω → ℝ) (B : Ω → ℝ)
    (hB : ∀ ω, 0 ≤ B ω) (hu : ∀ i ω, |u i ω| ≤ B ω)
    (hF : spectralRadius ℂ (F.map (algebraMap ℝ ℂ)) < 1) (n : ℕ) (ω : Ω) (r : Fin b) :
    |linearNoiseRun F c u n ω r| ≤ B ω * ∑' j, |((F ^ j) *ᵥ c) r| := by
  exact initial_reference_response_bounded F c u B hB hu
    (stable_matrix_impulse_summable F c hF) n ω r

end GramCov
