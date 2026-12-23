import Paper.ConditionalGram
import Paper.ConditionalTrace
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace GramCov
open Matrix RLS

noncomputable def linearNoiseRun {Ω : Type*} {b : ℕ} (F : Mat b) (c : Vec b)
    (w : ℕ → Ω → ℝ) : ℕ → Ω → Vec b
  | 0, _ => 0
  | n + 1, ω => F *ᵥ linearNoiseRun F c w n ω + w n ω • c

theorem linear_noise_prefix {Ω : Type*} {b : ℕ} (F : Mat b) (c : Vec b)
    (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    linearNoiseRun F c w n ω =
      ∑ i ∈ Finset.range n, w i ω • ((F ^ (n - (i + 1))) *ᵥ c) := by
  induction n with
  | zero => simp [linearNoiseRun]
  | succ n ih =>
    rw [linearNoiseRun, ih, Matrix.mulVec_sum, Finset.sum_range_succ]
    have he (i : ℕ) (hi : i ∈ Finset.range n) :
        F *ᵥ (w i ω • ((F ^ (n - (i + 1))) *ᵥ c)) =
          w i ω • ((F ^ (n + 1 - (i + 1))) *ᵥ c) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ']
      have hnat : n - (i + 1) + 1 = n + 1 - (i + 1) := by
        have := Finset.mem_range.mp hi
        omega
      rw [hnat]
    rw [show F ^ (n + 1 - (n + 1)) *ᵥ c = c by simp]
    congr 1
    exact Finset.sum_congr rfl he

theorem causal_kernel_prefix {Ω : Type*} (c : ℕ → ℝ) (w : ℕ → Ω → ℝ)
    (n : ℕ) (j : Fin n) (ω : Ω) :
    (∑ i : Fin n, causalKernel c i j * w i.val ω) =
      ∑ i ∈ Finset.range j.val, c (j.val - (i + 1)) * w i ω := by
  classical
  let f := fun i : ℕ => if i < j.val then c (j.val - (i + 1)) * w i ω else 0
  have he : (∑ i : Fin n, causalKernel c i j * w i.val ω) = ∑ i ∈ Finset.range n, f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp only [causalKernel, f]
    split_ifs <;> simp
  rw [he]
  calc
    _ = ∑ i ∈ Finset.range j.val, f i := by
      symm
      apply Finset.sum_subset (Finset.range_mono j.isLt.le)
      intro i _ hi
      have hnot : ¬i < j.val := by simpa using hi
      simp [f, hnot]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [f, Finset.mem_range.mp hi]

theorem finite_noise_state_is_actual_run {Ω : Type*} {b : ℕ} (F : Mat b) (c : Vec b)
    (w : ℕ → Ω → ℝ) (n : ℕ) (j : Fin n) (ω : Ω) :
    finiteNoiseState (fun r a => ((F ^ a) *ᵥ c) r) w n j ω = linearNoiseRun F c w j.val ω := by
  ext r
  rw [linear_noise_prefix]
  change (∑ i : Fin n, causalKernel (fun a => ((F ^ a) *ᵥ c) r) i j * w i.val ω) = _
  rw [causal_kernel_prefix]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem actual_run_initial {Ω : Type*} {b : ℕ} (F : Mat b) (c : Vec b)
    (w : ℕ → Ω → ℝ) (ω : Ω) : linearNoiseRun F c w 0 ω = 0 := rfl

theorem actual_run_successor {Ω : Type*} {b : ℕ} (F : Mat b) (c : Vec b)
    (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    linearNoiseRun F c w (n + 1) ω = F *ᵥ linearNoiseRun F c w n ω + w n ω • c := rfl

noncomputable def linearNoiseRunFrom {Ω : Type*} {b : ℕ} (F : Mat b) (c : Vec b)
    (w : ℕ → Ω → ℝ) (s₀ : Ω → Vec b) : ℕ → Ω → Vec b
  | 0, ω => s₀ ω
  | n + 1, ω => F *ᵥ linearNoiseRunFrom F c w s₀ n ω + w n ω • c

theorem nonzero_initial_noise_decomposition {Ω : Type*} {b : ℕ} (F : Mat b) (c : Vec b)
    (w : ℕ → Ω → ℝ) (s₀ : Ω → Vec b) (n : ℕ) (ω : Ω) :
    linearNoiseRunFrom F c w s₀ n ω = (F ^ n) *ᵥ s₀ ω + linearNoiseRun F c w n ω := by
  induction n with
  | zero => simp [linearNoiseRunFrom, linearNoiseRun]
  | succ n ih =>
    rw [linearNoiseRunFrom, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← pow_succ', linearNoiseRun]
    exact add_assoc _ _ _

open MeasureTheory
open scoped ProbabilityTheory

theorem actual_noise_covariance_bounds {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (variance : ℝ) (hvar0 : 0 < variance)
    (hw : ∀ i, StronglyMeasurable[ℱ (i + 1)] (w i))
    (hmean : ∀ i, μ[w i | ℱ i] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ i, μ[fun ω => w i ω * w i ω | ℱ i] =ᵐ[μ] fun _ => variance)
    {b d : ℕ} (F : Mat b) (c : Vec b)
    (hc : ∀ r, Summable (fun j => |((F ^ j) *ᵥ c) r|))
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
  have h := finite_state_covariance_and_dual_trace μ ℱ w variance hvar0 hw hmean hvar
    (fun r j => ((F ^ j) *ᵥ c) r) hc n v hv hvb
  simpa only [finite_noise_state_is_actual_run] using h

end GramCov
