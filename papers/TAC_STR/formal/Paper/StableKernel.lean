import Paper.GramCovariance
import Mathlib.Topology.Algebra.InfiniteSum.Order

set_option autoImplicit false

namespace GramCov

noncomputable def causalKernel (c : ℕ → ℝ) {n : ℕ} (i j : Fin n) : ℝ :=
  if i.val < j.val then c (j.val - (i.val + 1)) else 0

theorem causal_kernel_row (c : ℕ → ℝ) (hc : Summable (fun a => |c a|))
    (n : ℕ) (i : Fin n) :
    (∑ j, |causalKernel c i j|) ≤ ∑' a, |c a| := by
  classical
  let s := Finset.univ.filter (fun j : Fin n => i.val < j.val)
  have hinj : Set.InjOn (fun j : Fin n => j.val - (i.val + 1)) s := by
    intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    dsimp at he
    apply Fin.ext
    omega
  have he : (∑ j, |causalKernel c i j|) = ∑ j ∈ s, |c (j.val - (i.val + 1))| := by
    simp only [causalKernel, apply_ite abs, abs_zero, s, Finset.sum_filter]
  rw [he]
  rw [← Finset.sum_image (f := fun t : ℕ => |c t|) (g := fun j : Fin n => j.val - (i.val + 1)) hinj]
  exact hc.sum_le_tsum _ (fun _ _ => abs_nonneg _)

theorem causal_kernel_column (c : ℕ → ℝ) (hc : Summable (fun a => |c a|))
    (n : ℕ) (j : Fin n) :
    (∑ i, |causalKernel c i j|) ≤ ∑' a, |c a| := by
  classical
  let s := Finset.univ.filter (fun i : Fin n => i.val < j.val)
  have hinj : Set.InjOn (fun i : Fin n => j.val - (i.val + 1)) s := by
    intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    dsimp at he
    apply Fin.ext
    omega
  have he : (∑ i, |causalKernel c i j|) = ∑ i ∈ s, |c (j.val - (i.val + 1))| := by
    simp only [causalKernel, apply_ite abs, abs_zero, s, Finset.sum_filter]
  rw [he]
  rw [← Finset.sum_image (f := fun t : ℕ => |c t|) (g := fun i : Fin n => j.val - (i.val + 1)) hinj]
  exact hc.sum_le_tsum _ (fun _ _ => abs_nonneg _)

open MeasureTheory
open scoped ProbabilityTheory

theorem stable_filter_covariance {Ω K : Type*} [Fintype K]
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (hm : m ≤ mΩ) (n : ℕ) (w a : Fin n → Ω → ℝ)
    (c : K → ℕ → ℝ) (hc : ∀ r, Summable (fun j => |c r j|))
    (variance : ℝ) (hv : 0 ≤ variance)
    (ha : ∀ j, StronglyMeasurable[m] (a j))
    (hab : ∀ j, ∃ C, ∀ ω, ‖a j ω‖ ≤ C)
    (hw : ∀ i j, Integrable (fun ω => w i ω * w j ω) μ)
    (horth : ∀ i j, μ[fun ω => w i ω * w j ω | m] =ᵐ[μ]
      fun _ => if i = j then variance else 0) :
    μ[fun ω => ∑ r, (∑ j, (∑ i, causalKernel (c r) i j * w i ω) * a j ω) ^ 2 | m] ≤ᵐ[μ]
      fun ω => variance * (∑ r, (∑' j, |c r j|) ^ 2) * ∑ j, a j ω ^ 2 := by
  have h := conditional_vector_filter_energy m μ hm w a (fun r => causalKernel (c r))
    variance (fun r => ∑' j, |c r j|) (fun r => ∑' j, |c r j|) hv
    (fun r => tsum_nonneg fun _ => abs_nonneg _)
    (fun r => causal_kernel_row (c r) (hc r) n)
    (fun r => causal_kernel_column (c r) (hc r) n) ha hab hw horth
  simpa only [sq] using h

theorem martingale_stable_filter_covariance {Ω K : Type*} [Fintype K]
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ) (variance : ℝ) (hv : 0 ≤ variance)
    (hw : ∀ i, StronglyMeasurable[F (i + 1)] (w i))
    (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hmean : ∀ i, μ[w i | F i] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ i, μ[fun ω => w i ω * w i ω | F i] =ᵐ[μ] fun _ => variance)
    (c : K → ℕ → ℝ) (hc : ∀ r, Summable (fun j => |c r j|))
    (n : ℕ) (a : Fin n → Ω → ℝ)
    (ha : ∀ j, StronglyMeasurable[F 0] (a j))
    (hab : ∀ j, ∃ C, ∀ ω, ‖a j ω‖ ≤ C) :
    μ[fun ω => ∑ r, (∑ j, (∑ i, causalKernel (c r) i j * w i.val ω) * a j ω) ^ 2 | F 0] ≤ᵐ[μ]
      fun ω => variance * (∑ r, (∑' j, |c r j|) ^ 2) * ∑ j, a j ω ^ 2 := by
  apply stable_filter_covariance (F 0) μ (F.le 0) n (fun i => w i.val) a c hc variance hv ha hab
  · intro i j
    exact (hL2 i.val).integrable_mul (hL2 j.val)
  · intro i j
    simpa only [Fin.val_inj] using
      innovation_conditional_covariance μ F w variance hw hL2 hmean hvar i.val j.val

end GramCov
