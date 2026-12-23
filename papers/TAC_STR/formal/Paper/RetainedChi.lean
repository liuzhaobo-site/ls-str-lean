import Paper.NoiseUpdate
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
open Real MeasureTheory ProbabilityTheory Paper002
open scoped BigOperators
namespace GramCov.LocalEnergy

noncomputable def prefixRetained {Ω : Type*} (ψ : ℕ → Ω → ℝ) (L : Ω → ℝ)
    (keep : ℕ → Ω → Prop) (n : ℕ) (ω : Ω) : ℝ := by
  classical
  exact if keep n ω ∧ (∑ j ∈ Finset.range (n+1),ψ j ω)≤L ω then ψ n ω else 0

theorem prefix_retained_nonnegative {Ω : Type*} (ψ : ℕ → Ω → ℝ) (L : Ω → ℝ)
    (keep : ℕ → Ω → Prop) (hψ : ∀ n ω,0≤ψ n ω) (n : ℕ) (ω : Ω) :
    0≤prefixRetained ψ L keep n ω := by
  classical
  unfold prefixRetained
  split_ifs
  · exact hψ n ω
  · exact le_rfl

theorem prefix_retained_below_raw {Ω : Type*} (ψ : ℕ → Ω → ℝ) (L : Ω → ℝ)
    (keep : ℕ → Ω → Prop) (hψ : ∀ n ω,0≤ψ n ω) (n : ℕ) (ω : Ω) :
    (∑ j ∈ Finset.range n,prefixRetained ψ L keep j ω)≤∑ j ∈ Finset.range n,ψ j ω := by
  classical
  apply Finset.sum_le_sum
  intro j hj
  unfold prefixRetained
  split_ifs
  · exact le_rfl
  · exact hψ j ω

theorem prefix_retained_actual_budget {Ω : Type*} (ψ : ℕ → Ω → ℝ) (L : Ω → ℝ)
    (keep : ℕ → Ω → Prop) (hψ : ∀ n ω,0≤ψ n ω) (hL : ∀ ω,0≤L ω) (n : ℕ) (ω : Ω) :
    (∑ j ∈ Finset.range n,prefixRetained ψ L keep j ω)≤L ω := by
  classical
  induction n with
  | zero => simpa only [Finset.sum_range_zero] using hL ω
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases hh : keep n ω ∧ (∑ j ∈ Finset.range (n+1),ψ j ω)≤L ω
    · rw [show prefixRetained ψ L keep n ω=ψ n ω by unfold prefixRetained;exact if_pos hh]
      have hb:=add_le_add_right (prefix_retained_below_raw ψ L keep hψ n ω) (ψ n ω)
      exact hb.trans (by simpa only [Finset.sum_range_succ] using hh.2)
    · simpa only [prefixRetained,hh,↓reduceIte,add_zero] using ih


theorem prefix_test_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (ψ : ℕ → Ω → ℝ) (L : Ω → ℝ) (keep : ℕ → Ω → Prop)
    (hψ : ∀ n,Measurable[F n] (ψ n)) (hL : Measurable[F 0] L)
    (hkeep : ∀ n,MeasurableSet[F n] {ω|keep n ω}) (n : ℕ) :
    MeasurableSet[F n] {ω|keep n ω ∧ (∑ j ∈ Finset.range (n+1),ψ j ω)≤L ω} := by
  letI : MeasurableSpace Ω:=F n
  exact (hkeep n).inter (measurableSet_le
    (Finset.measurable_sum _ (fun j hj => (hψ j).mono
      (F.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) le_rfl))
    (hL.mono (F.mono (Nat.zero_le n)) le_rfl))

theorem prefix_retained_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (ψ : ℕ → Ω → ℝ) (L : Ω → ℝ) (keep : ℕ → Ω → Prop)
    (hψ : ∀ n,Measurable[F n] (ψ n)) (hL : Measurable[F 0] L)
    (hkeep : ∀ n,MeasurableSet[F n] {ω|keep n ω}) (n : ℕ) :
    Measurable[F n] (prefixRetained ψ L keep n) := by
  classical
  letI : MeasurableSpace Ω:=F n
  have hs : Measurable (fun ω => ∑ j ∈ Finset.range (n+1),ψ j ω) :=
    Finset.measurable_sum _ (fun j hj => (hψ j).mono
      (F.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) le_rfl)
  have hc : MeasurableSet {ω|keep n ω ∧ (∑ j ∈ Finset.range (n+1),ψ j ω)≤L ω} :=
    (hkeep n).inter (measurableSet_le hs (hL.mono (F.mono (Nat.zero_le n)) le_rfl))
  exact (hψ n).ite hc measurable_const

theorem prefix_retained_agrees {Ω : Type*} (ψ : ℕ → Ω → ℝ) (L : Ω → ℝ)
    (keep : ℕ → Ω → Prop) (n : ℕ) (ω : Ω)
    (hkeep : keep n ω) (hbudget : (∑ j ∈ Finset.range (n+1),ψ j ω)≤L ω) :
    prefixRetained ψ L keep n ω=ψ n ω := by
  classical
  unfold prefixRetained
  exact if_pos ⟨hkeep,hbudget⟩

theorem prefix_retained_weighted_series {Ω : Type*} (ψ : ℕ → Ω → ℝ) (L : Ω → ℝ)
    (keep : ℕ → Ω → Prop) (ell : ℕ → Ω → ℝ) (γ : ℝ) (hγ : γ<1)
    (hψ : ∀ n ω,0≤ψ n ω) (hL : ∀ ω,0<L ω) (hell : ∀ n ω,0≤ell n ω) (ω : Ω) :
    Summable (fun n : ℕ => (L ω+(n:ℝ))^(γ-1)*prefixRetained ψ L keep n ω/(L ω+ell n ω)) ∧
    (∑' n : ℕ,(L ω+(n:ℝ))^(γ-1)*prefixRetained ψ L keep n ω/(L ω+ell n ω))≤(L ω)^(γ-1) := by
  have hLp:=hL ω
  have hn (n : ℕ) : 0≤(L ω+(n:ℝ))^(γ-1)*prefixRetained ψ L keep n ω/(L ω+ell n ω) :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (prefix_retained_nonnegative ψ L keep hψ n ω))
      (add_nonneg (hL ω).le (hell n ω))
  have hb (N : ℕ) : (∑ n ∈ Finset.range N,(L ω+(n:ℝ))^(γ-1)*prefixRetained ψ L keep n ω/(L ω+ell n ω))≤(L ω)^(γ-1) := by
    have ht (n : ℕ) : (L ω+(n:ℝ))^(γ-1)*prefixRetained ψ L keep n ω/(L ω+ell n ω)≤
        ((L ω)^(γ-1)/L ω)*prefixRetained ψ L keep n ω := by
      have hp:=Real.rpow_le_rpow_of_nonpos (hL ω) (le_add_of_nonneg_right (Nat.cast_nonneg n)) (by linarith : γ-1≤0)
      have he:=prefix_retained_nonnegative ψ L keep hψ n ω
      calc
        _ ≤ (L ω)^(γ-1)*prefixRetained ψ L keep n ω/(L ω+ell n ω) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp he) (add_nonneg (hL ω).le (hell n ω))
        _ ≤ (L ω)^(γ-1)*prefixRetained ψ L keep n ω/L ω :=
          div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (hL ω).le _) he) (hL ω)
            (le_add_of_nonneg_right (hell n ω))
        _ = _ := by ring
    have hs:=Finset.sum_le_sum (s:=Finset.range N) (fun n hn => ht n)
    rw [←Finset.mul_sum] at hs
    have hm:=mul_le_mul_of_nonneg_left (prefix_retained_actual_budget ψ L keep hψ (fun ω => (hL ω).le) N ω)
      (div_nonneg (Real.rpow_nonneg (hL ω).le (γ-1)) (hL ω).le)
    exact hs.trans (by simpa only [div_mul_cancel₀ _ (hL ω).ne'] using hm)
  exact ⟨summable_of_sum_range_le hn hb,Real.tsum_le_of_sum_range_le hn hb⟩

end GramCov.LocalEnergy
