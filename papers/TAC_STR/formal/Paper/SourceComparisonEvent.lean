import Paper.SourceNonexitEntryScore
import Paper.SourceB3Conditional
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Matrix MeasureTheory ProbabilityTheory
open GramCov.RLS GramCov.LocalEnergy Paper002.Moment
open scoped BigOperators MatrixOrder
namespace GramCov.Nonexit

local instance comparisonMatrixMeasurableSub (d : ℕ) : MeasurableSub₂ (Mat d) :=
  inferInstanceAs (MeasurableSub₂ (Fin d→Fin d→ℝ))

theorem finite_matrix_order_event_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (A B : Ω→Mat d) (hA : Measurable A) (hB : Measurable B) :
    MeasurableSet {ω|A ω≤B ω} := by
  convert (GramCov.matrix_order_failure_measurable (fun ω=>A ω-B ω) (hA.sub hB) 0).compl using 1
  ext ω
  simp only [Set.mem_setOf_eq,Set.mem_compl_iff,not_not,sub_nonpos]

/-- The whole strict-prefix B3 comparison property is an actual measurable event, not a choice of a nonmeasurable full-probability subset. -/
theorem actual_prefix_comparison_event_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (e : ℕ→Ω→Vec d) (B M : ℕ→Ω→Mat d)
    (he : ∀n,Measurable (e n)) (hB : ∀n,Measurable (B n)) (hM : ∀n,Measurable (M n))
    (δ c0 c1 C1 : ℝ) :
    MeasurableSet {ω|∀N : ℕ,
      (∀j<N,‖WithLp.toLp 2 (e j ω)‖<δ ∧ ∀x : Vec d,c0*(x ⬝ᵥ(B j ω*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))→
      c1 • B N ω≤M N ω ∧ M N ω≤C1 • B N ω} := by
  let Prefix:=fun N ω=>∀j<N,‖WithLp.toLp 2 (e j ω)‖<δ ∧ ∀x : Vec d,c0*(x ⬝ᵥ(B j ω*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx)
  have hPre (N : ℕ) : MeasurableSet {ω|Prefix N ω}:=by
    simp only [Prefix,Set.setOf_forall]
    exact MeasurableSet.iInter (fun j=>MeasurableSet.iInter (fun hj=>
      (measurableSet_lt (euclidean_norm_measurable _ (he j)) measurable_const).inter
        (quadratic_domination_measurable (B j) (M j) c0 (hB j) (hM j))))
  have hCmp (N : ℕ) : MeasurableSet {ω|c1 • B N ω≤M N ω ∧ M N ω≤C1 • B N ω}:=
    (finite_matrix_order_event_measurable _ _ ((hB N).const_smul c1) (hM N)).inter
      (finite_matrix_order_event_measurable _ _ (hM N) ((hB N).const_smul C1))
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro N
  have hs : {ω|Prefix N ω→c1 • B N ω≤M N ω ∧ M N ω≤C1 • B N ω}=
      {ω|Prefix N ω}ᶜ∪{ω|c1 • B N ω≤M N ω ∧ M N ω≤C1 • B N ω}:=by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_compl_iff,imp_iff_not_or]
  rw [show {ω|(∀j<N,‖WithLp.toLp 2 (e j ω)‖<δ ∧ ∀x : Vec d,c0*(x ⬝ᵥ(B j ω*ᵥx))≤x ⬝ᵥ(M j ω*ᵥx))→
      c1 • B N ω≤M N ω ∧ M N ω≤C1 • B N ω}={ω|Prefix N ω→c1 • B N ω≤M N ω ∧ M N ω≤C1 • B N ω} from rfl,hs]
  exact (hPre N).compl.union (hCmp N)

/-- Removing the null exceptional comparison paths preserves the original conditional success probability on Entry. -/
theorem conditional_comparison_refinement {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω)
    (Entry G C : Set Ω) (hEntry : MeasurableSet[m] Entry) (hG : MeasurableSet[mΩ] G)
    (hGood : ∀ᵐω∂μ,ω∈G→ω∈Entry→ω∈C) :
    ∀ᵐω∂μ,ω∈Entry→
      μ[((G∩Entry)∩C).indicator (fun _=>(1:ℝ))|m] ω=μ[G.indicator (fun _=>(1:ℝ))|m] ω := by
  classical
  have hpoint : ((G∩Entry)∩C).indicator (fun _=>(1:ℝ))=ᵐ[μ]Entry.indicator (G.indicator (fun _=>(1:ℝ))):=by
    filter_upwards [hGood] with ω hg
    by_cases he:ω∈Entry
    · by_cases hge:ω∈G
      · simp [he,hge,hg hge he]
      · simp [he,hge]
    · simp [he]
  have hp:=condExp_congr_ae hpoint (m:=m)
  have hi:=condExp_indicator ((integrable_const (μ:=μ) (1:ℝ)).indicator hG) hEntry
  filter_upwards [hp,hi] with ω hp hi
  intro he
  rw [hp,hi]
  simp only [Set.indicator_of_mem he]

end GramCov.Nonexit
