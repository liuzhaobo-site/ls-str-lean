import Paper.FrobeniusConditional
import Paper.CrossSummation

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory Filter
open scoped ProbabilityTheory Topology

theorem matrix_vector_energy_bound {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (x : Vec b) : (∑ i, (A *ᵥ x) i ^ 2) ≤ (∑ i, ∑ j, A i j ^ 2) * ∑ j, x j ^ 2 := by
  calc
    _ ≤ ∑ i, (∑ j, A i j ^ 2) * ∑ j, x j ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x
    _ = _ := by rw [Finset.sum_mul]

theorem cross_energy_comparison {a b d : ℕ} (G : Mat d) (hG : G.PosSemidef)
    (C : Matrix (Fin b) (Fin d) ℝ)
    (hCG : C = C * gramInverse G hG.1 * G)
    (Q : Matrix (Fin a) (Fin b) ℝ) (R : Matrix (Fin a) (Fin d) ℝ)
    (e : Vec d) (β : Vec b) (M B B' : ℝ) (hM : 0 ≤ M)
    (hQ : ∀ y : Vec b, (∑ i, (Q *ᵥ y) i ^ 2) ≤ M * ∑ j, y j ^ 2)
    (he : e ⬝ᵥ (G *ᵥ e) ≤ B) (hβ : (∑ j, β j ^ 2) ≤ B') :
    (∑ i, (Q *ᵥ (C *ᵥ e)) i ^ 2) + (∑ i, ((R * Cᵀ) *ᵥ β) i ^ 2) ≤
      M * B * Matrix.trace (C * gramInverse G hG.1 * Cᵀ) +
        B' * (∑ i, ∑ j, (R * Cᵀ) i j ^ 2) := by
  have hγ := gram_dual_energy_nonnegative G hG C
  have hdual := gram_dual_energy_bound G hG C hCG e
  have hfirst := (hQ (C *ᵥ e)).trans (mul_le_mul_of_nonneg_left hdual hM)
  have hsecond := (matrix_vector_energy_bound (R * Cᵀ) β).trans
    (mul_le_mul_of_nonneg_left hβ (Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => sq_nonneg _))))
  have hf : M * (Matrix.trace (C * gramInverse G hG.1 * Cᵀ) * (e ⬝ᵥ (G *ᵥ e))) ≤
      M * B * Matrix.trace (C * gramInverse G hG.1 * Cᵀ) := by
    have hh := mul_le_mul_of_nonneg_left he (mul_nonneg hM hγ)
    nlinarith
  have hs : (∑ i, ∑ j, (R * Cᵀ) i j ^ 2) * B' =
      B' * (∑ i, ∑ j, (R * Cᵀ) i j ^ 2) := mul_comm _ _
  linarith

theorem stopped_reference_cross_bound {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {a b d : ℕ} (L H D M K κ₁ κ₂ : ℝ)
    (hL : 1 ≤ L) (hH : L ≤ H) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (τ : Ω → WithTop ℕ) (hτ : ∀ n : ℕ, MeasurableSet {ω | (n : WithTop ℕ) < τ ω})
    (G : ℕ → Ω → Mat d) (hG : ∀ n ω, (G n ω).PosSemidef)
    (C : ℕ → Ω → Matrix (Fin b) (Fin d) ℝ)
    (hCG : ∀ n ω, C n ω = C n ω * gramInverse (G n ω) (hG n ω).1 * G n ω)
    (Q : ℕ → Ω → Matrix (Fin a) (Fin b) ℝ)
    (R : ℕ → Ω → Matrix (Fin a) (Fin d) ℝ)
    (e : ℕ → Ω → Vec d) (β : ℕ → Ω → Vec b)
    (hγi : ∀ n, Integrable (fun ω => Matrix.trace
      (C n ω * gramInverse (G n ω) (hG n ω).1 * (C n ω)ᵀ)) μ)
    (hfi : ∀ n, Integrable (fun ω => ∑ i, ∑ j, (R n ω * (C n ω)ᵀ) i j ^ 2) μ)
    (hγce : ∀ n, μ[fun ω => Matrix.trace
      (C n ω * gramInverse (G n ω) (hG n ω).1 * (C n ω)ᵀ) | m] ≤ᵐ[μ] fun _ => κ₁)
    (hfce : ∀ n, μ[fun ω => ∑ i, ∑ j, (R n ω * (C n ω)ᵀ) i j ^ 2 | m] ≤ᵐ[μ]
      fun _ => κ₂ / (L + n))
    (hQ : ∀ (n : ℕ) (ω : Ω), (n : WithTop ℕ) < τ ω → ∀ y : Vec b,
      (∑ i, (Q n ω *ᵥ y) i ^ 2) ≤ M / (L + n)^2 * ∑ j, y j ^ 2)
    (he : ∀ (n : ℕ) (ω : Ω), (n : WithTop ℕ) < τ ω →
      e n ω ⬝ᵥ (G n ω *ᵥ e n ω) ≤ K * (D + Real.log (1 + (n : ℝ) / H)))
    (hβ : ∀ (n : ℕ) (ω : Ω), (n : WithTop ℕ) < τ ω →
      (∑ j, β n ω j ^ 2) ≤ K * (D + Real.log (1 + (n : ℝ) / H)) / (L + n))
    (hu : ∀ n, AEStronglyMeasurable (fun ω =>
      (∑ i, (Q n ω *ᵥ (C n ω *ᵥ e n ω)) i ^ 2) +
      (∑ i, ((R n ω * (C n ω)ᵀ) *ᵥ β n ω) i ^ 2)) μ) :
    let u := fun n ω => (∑ i, (Q n ω *ᵥ (C n ω *ᵥ e n ω)) i ^ 2) +
      (∑ i, ((R n ω * (C n ω)ᵀ) *ᵥ β n ω) i ^ 2)
    let v := fun n : ℕ => {ω | (n : WithTop ℕ) < τ ω}.indicator (u n)
    Integrable (fun ω => ∑' n, v n ω) μ ∧
    μ[fun ω => ∑' n, v n ω | m] ≤ᵐ[μ]
      fun _ => 2 * (K * (M * κ₁ + κ₂)) * (D + 1) / L := by
  classical
  let γ := fun n ω => Matrix.trace (C n ω * gramInverse (G n ω) (hG n ω).1 * (C n ω)ᵀ)
  let f := fun n ω => ∑ i, ∑ j, (R n ω * (C n ω)ᵀ) i j ^ 2
  let A := fun n ω => M * γ n ω + (L + n) * f n ω
  have hx (n : ℕ) : 0 < L + (n : ℝ) := by positivity
  have hAi (n : ℕ) : Integrable (A n) μ :=
    ((hγi n).const_mul M).add ((hfi n).const_mul (L + n))
  have hAn (n : ℕ) : 0 ≤ᵐ[μ] A n := by
    filter_upwards with ω
    exact add_nonneg (mul_nonneg hM (gram_dual_energy_nonnegative _ (hG n ω) _))
      (mul_nonneg (hx n).le (Finset.sum_nonneg (fun i _ =>
        Finset.sum_nonneg (fun j _ => sq_nonneg _))))
  have hAce (n : ℕ) : μ[A n | m] ≤ᵐ[μ] fun _ => M * κ₁ + κ₂ := by
    have hsum := condExp_add ((hγi n).const_mul M) ((hfi n).const_mul (L + n)) m
    have hmul₁ := condExp_smul (μ := μ) (m := m) M (γ n)
    have hmul₂ := condExp_smul (μ := μ) (m := m) (L + (n : ℝ)) (f n)
    filter_upwards [hsum, hmul₁, hmul₂, hγce n, hfce n] with ω hs hm₁ hm₂ h₁ h₂
    change μ[A n | m] ω = μ[fun ω => M * γ n ω | m] ω +
      μ[fun ω => (L + n) * f n ω | m] ω at hs
    change μ[fun ω => M * γ n ω | m] ω = M * μ[γ n | m] ω at hm₁
    change μ[fun ω => (L + n) * f n ω | m] ω = (L + n) * μ[f n | m] ω at hm₂
    rw [hs, hm₁, hm₂]
    have h₂' := mul_le_mul_of_nonneg_left h₂ (hx n).le
    have hcancel : (L + n) * (κ₂ / (L + n)) = κ₂ := by field_simp
    rw [hcancel] at h₂'
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ hM) h₂'
  apply conditional_stopped_energy_series m μ hm L H D K (M * κ₁ + κ₂)
    hL hH hD hK (add_nonneg (mul_nonneg hM hκ₁) hκ₂) τ hτ _ A hu
    (fun n => Filter.Eventually.of_forall (fun ω => add_nonneg
      (Finset.sum_nonneg (fun i _ => sq_nonneg _))
      (Finset.sum_nonneg (fun i _ => sq_nonneg _)))) hAi hAn hAce
  intro n
  filter_upwards with ω ht
  have hh := cross_energy_comparison (G n ω) (hG n ω) (C n ω) (hCG n ω)
    (Q n ω) (R n ω) (e n ω) (β n ω)
    (M / (L + n)^2) (K * (D + Real.log (1 + (n : ℝ) / H)))
    (K * (D + Real.log (1 + (n : ℝ) / H)) / (L + n))
    (div_nonneg hM (sq_nonneg _)) (hQ n ω ht) (he n ω ht) (hβ n ω ht)
  convert hh using 1 <;> dsimp [A, γ, f] <;> field_simp <;> ring

end GramCov
