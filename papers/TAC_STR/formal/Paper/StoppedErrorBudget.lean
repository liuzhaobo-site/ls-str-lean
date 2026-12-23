import Paper.CountableErrorBudget
import Paper.StoppedPredictability
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix MeasureTheory Set
open scoped BigOperators MatrixOrder Classical
namespace GramCov.LocalEnergy

noncomputable def prefixErrorBudget {Ω : Type*} (P : ℕ→Ω→Prop) (f : ℕ→Ω→ℝ) (edge : ℕ) (ω : Ω) : ℝ :=
  (countableErrorBudget (fun n=>{ω | ∀N : ℕ,P N ω→(∑t∈Finset.Ico edge N,f t ω)≤(n:ℝ)}) ω:ℝ)

theorem prefix_error_budget_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ→Ω→Prop) (hP : ∀N,MeasurableSet {ω | P N ω})
    (f : ℕ→Ω→ℝ) (hf : ∀t,Measurable (f t)) (edge : ℕ) : Measurable (prefixErrorBudget P f edge) := by
  apply (measurable_of_countable (fun n : ℕ=>(n:ℝ))).comp
  apply countable_error_budget_measurable
  intro n
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro N
  convert (hP N).compl.union (measurableSet_le (Finset.measurable_fun_sum (Finset.Ico edge N) (fun t ht=>hf t)) (measurable_const (a:=(n:ℝ)))) using 1
  ext ω
  simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_compl_iff]
  tauto

theorem prefix_error_budget_bound {Ω : Type*} (P : ℕ→Ω→Prop) (f : ℕ→Ω→ℝ) (edge : ℕ) (ω : Ω) (a : ℝ)
    (ha : 0≤a) (hcap : ∀N : ℕ,P N ω→(∑t∈Finset.Ico edge N,f t ω)≤a) :
    0≤prefixErrorBudget P f edge ω ∧ prefixErrorBudget P f edge ω≤a+1 ∧
      ∀N : ℕ,P N ω→(∑t∈Finset.Ico edge N,f t ω)≤prefixErrorBudget P f edge ω := by
  let A:=fun n : ℕ=>{ω | ∀N : ℕ,P N ω→(∑t∈Finset.Ico edge N,f t ω)≤(n:ℝ)}
  have hmember : ω∈A ⌈a⌉₊:=fun N hp=>(hcap N hp).trans (Nat.le_ceil a)
  have hle:=(countable_error_budget_le A ω ⌈a⌉₊ hmember)
  have hs:=countable_error_budget_valid A ω ⟨⌈a⌉₊,hmember⟩
  refine ⟨Nat.cast_nonneg _,?_,hs⟩
  have hh : (countableErrorBudget A ω:ℝ)≤(⌈a⌉₊:ℝ):=by exact_mod_cast hle
  exact hh.trans (Nat.ceil_lt_add_one ha).le

noncomputable def matrixComparisonBudget {Ω : Type*} (d edge : ℕ) (D : ℕ→Ω→GramCov.RLS.Mat d) (ω : Ω) : ℝ :=
  (countableErrorBudget (fun n=>{ω | ∀N : ℕ,(∑t∈Finset.Ico edge N,D t ω)≤(n:ℝ) •(1:GramCov.RLS.Mat d)}) ω:ℝ)

theorem matrix_comparison_budget_measurable {Ω : Type*} [MeasurableSpace Ω]
    (d edge : ℕ) (D : ℕ→Ω→GramCov.RLS.Mat d) (hD : ∀t,Measurable (D t)) :
    Measurable (matrixComparisonBudget d edge D) := by
  exact (measurable_of_countable (fun n : ℕ=>(n:ℝ))).comp (countable_error_budget_measurable _ (fun n=>GramCov.SourceWeak.all_time_matrix_comparison_measurable d edge D hD n))

theorem matrix_comparison_budget_bound {Ω : Type*} (d edge : ℕ) (D : ℕ→Ω→GramCov.RLS.Mat d) (ω : Ω) (a : ℝ)
    (ha : 0≤a) (hcap : ∀N : ℕ,(∑t∈Finset.Ico edge N,D t ω)≤a •(1:GramCov.RLS.Mat d)) :
    0≤matrixComparisonBudget d edge D ω ∧ matrixComparisonBudget d edge D ω≤a+1 ∧
      ∀N : ℕ,(∑t∈Finset.Ico edge N,D t ω)≤matrixComparisonBudget d edge D ω •(1:GramCov.RLS.Mat d) := by
  let A:=fun n : ℕ=>{ω | ∀N : ℕ,(∑t∈Finset.Ico edge N,D t ω)≤(n:ℝ) •(1:GramCov.RLS.Mat d)}
  have hscalar : a •(1:GramCov.RLS.Mat d)≤(⌈a⌉₊:ℝ) •(1:GramCov.RLS.Mat d):=by
    rw [Matrix.le_iff,←sub_smul]
    exact Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr (Nat.le_ceil a))
  have hmember : ω∈A ⌈a⌉₊:=fun N=>(hcap N).trans hscalar
  have hle:=countable_error_budget_le A ω ⌈a⌉₊ hmember
  have hs:=countable_error_budget_valid A ω ⟨⌈a⌉₊,hmember⟩
  refine ⟨Nat.cast_nonneg _,?_,hs⟩
  have hh : (countableErrorBudget A ω:ℝ)≤(⌈a⌉₊:ℝ):=by exact_mod_cast hle
  exact hh.trans (Nat.ceil_lt_add_one ha).le
end GramCov.LocalEnergy
