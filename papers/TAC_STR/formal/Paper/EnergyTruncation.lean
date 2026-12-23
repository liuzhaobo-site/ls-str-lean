import Paper.InitialEnergy
import Mathlib.Probability.Process.Stopping

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory
open scoped BigOperators ProbabilityTheory

noncomputable def energyPrefix {Ω : Type*} {d : ℕ} (v : ℕ → Ω → Vec d) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range N, ∑ i, v j ω i^2

def acceptedEnergy {Ω : Type*} {d : ℕ} (v : ℕ → Ω → Vec d) (envelope : ℕ → ℝ)
    (n : ℕ) : Set Ω := {ω | ∀ i ≤ n, energyPrefix v (i+1) ω ≤ envelope (i+1)}

noncomputable def energyTruncation {Ω : Type*} {d : ℕ} (v : ℕ → Ω → Vec d)
    (envelope : ℕ → ℝ) (n : ℕ) (ω : Ω) : Vec d :=
  (acceptedEnergy v envelope n).indicator (v n) ω

theorem accepted_energy_prefix {Ω : Type*} {d : ℕ} (v : ℕ → Ω → Vec d)
    (E : ℕ → ℝ) (n j : ℕ) (hj : j ≤ n) {ω : Ω} (h : ω ∈ acceptedEnergy v E n) :
    ω ∈ acceptedEnergy v E j := by
  intro i hi
  exact h i (hi.trans hj)

theorem energy_truncation_agrees {Ω : Type*} {d : ℕ} (v : ℕ → Ω → Vec d)
    (E : ℕ → ℝ) (n : ℕ) {ω : Ω} (h : ω ∈ acceptedEnergy v E n) :
    energyTruncation v E n ω = v n ω := Set.indicator_of_mem h _

theorem energy_truncation_prefix_bound {Ω : Type*} {d : ℕ} (v : ℕ → Ω → Vec d)
    (E : ℕ → ℝ) (hE0 : 0 ≤ E 0) (hE : Monotone E) (N : ℕ) (ω : Ω) :
    energyPrefix (energyTruncation v E) N ω ≤ E N := by
  classical
  induction N with
  | zero => simpa only [energyPrefix, Finset.range_zero, Finset.sum_empty] using hE0
  | succ N ih =>
    by_cases h : ω ∈ acceptedEnergy v E N
    · have he : energyPrefix (energyTruncation v E) (N+1) ω = energyPrefix v (N+1) ω := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [energy_truncation_agrees v E j (accepted_energy_prefix v E N j hjN h)]
      rw [he]
      exact h N le_rfl
    · have he : energyPrefix (energyTruncation v E) (N+1) ω =
          energyPrefix (energyTruncation v E) N ω := by
        simp only [energyPrefix, Finset.sum_range_succ, energyTruncation, Set.indicator_of_notMem h,
          Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, add_zero]
      rw [he]
      exact ih.trans (hE (Nat.le_succ N))

theorem accepted_energy_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (ℱ : Filtration ℕ mΩ) (v : ℕ → Ω → Vec d) (E : ℕ → ℝ)
    (hv : ∀ n i, Measurable[ℱ n] (fun ω => v n ω i)) (n : ℕ) :
    MeasurableSet[ℱ n] (acceptedEnergy v E n) := by
  have he : acceptedEnergy v E n = ⋂ i : ℕ, {ω | i ≤ n → energyPrefix v (i+1) ω ≤ E (i+1)} := by
    ext ω
    simp only [acceptedEnergy, Set.mem_setOf_eq, Set.mem_iInter]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ≤ n
  · simp only [hi, true_implies]
    apply measurableSet_le _ measurable_const
    apply Finset.measurable_fun_sum
    intro j hj
    apply Finset.measurable_fun_sum
    intro k hk
    exact ((hv j k).mono (ℱ.mono ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi)) le_rfl).pow_const 2
  · simp only [hi, false_implies, Set.setOf_true]
    exact MeasurableSet.univ

theorem energy_truncation_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (ℱ : Filtration ℕ mΩ) (v : ℕ → Ω → Vec d) (E : ℕ → ℝ)
    (hv : ∀ n i, Measurable[ℱ n] (fun ω => v n ω i)) (n : ℕ) (i : Fin d) :
    Measurable[ℱ n] (fun ω => energyTruncation v E n ω i) := by
  have he : (fun ω => energyTruncation v E n ω i) =
      (acceptedEnergy v E n).indicator (fun ω => v n ω i) := by
    funext ω
    by_cases h : ω ∈ acceptedEnergy v E n <;> simp [energyTruncation, h]
  rw [he]
  exact (hv n i).indicator (accepted_energy_measurable ℱ v E hv n)

theorem energy_truncation_stopped_agreement {Ω : Type*} {d : ℕ} (v : ℕ → Ω → Vec d)
    (E : ℕ → ℝ) (τ : Ω → WithTop ℕ) (ω : Ω)
    (hbound : ∀ n : ℕ, (n:WithTop ℕ)<τ ω → energyPrefix v (n+1) ω ≤ E (n+1))
    (n : ℕ) (hn : (n:WithTop ℕ)<τ ω) : energyTruncation v E n ω = v n ω := by
  apply energy_truncation_agrees
  intro i hi
  apply hbound i
  exact lt_of_le_of_lt (by exact_mod_cast hi) hn

end GramCov
