import Paper.StableFiniteTails
import Paper.StableGramEntryTail
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

theorem matrix_entry_tail_to_frobenius {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    {b : ℕ} (X : ℕ→Ω→GramCov.RLS.Mat b)
    (hX : ∀n r s,Measurable (fun ω=>X n ω r s))
    (p ε Ct : ℝ) (hp : 1<p) (hε : 0<ε) (hCt : 0≤Ct)
    (ht : ∀r s (R : ℝ),1≤R→
      μ[({ω | ∃n : ℕ,(ε/((b*b:ℕ)+1))*n+R< |X n ω r s|}).indicator
        (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>Ct*R^(1-p)) :
    ∃C : ℝ,0≤C ∧ ∀R : ℝ,((b*b:ℕ)+1)≤R→
      μ[({ω | ∃n : ℕ,ε*n+R< ‖matrixEuclidean (X n ω)‖}).indicator
        (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>C*R^(1-p) := by
  classical
  let d : ℝ:=(b*b:ℕ)+1
  have hd : 0<d:=by dsimp [d];positivity
  let C:=((b*b:ℕ):ℝ)*Ct*d^(p-1)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro R hR
  have hR0 : 0<R:=lt_of_lt_of_le hd hR
  have hRd : 1≤R/d:=(le_div_iff₀ hd).mpr (by simpa only [one_mul] using hR)
  let E : (Fin b×Fin b)→Set Ω:=fun i=>{ω | ∃n : ℕ,(ε/d)*n+R/d< |X n ω i.1 i.2|}
  let Eall : Set Ω:={ω | ∃n : ℕ,ε*n+R< ‖matrixEuclidean (X n ω)‖}
  have hE (i : Fin b×Fin b) : MeasurableSet (E i) := by
    simp only [E,Set.setOf_exists]
    exact MeasurableSet.iUnion (fun n=>measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX n i.1 i.2)))
  have hEall : MeasurableSet Eall := by
    simp only [Eall,Set.setOf_exists]
    exact MeasurableSet.iUnion (fun n=>measurableSet_lt measurable_const (matrix_frobenius_measurable _ (hX n)))
  have hsub : Eall⊆⋃i,E i := by
    intro ω hω
    obtain ⟨n,hn⟩:=hω
    by_contra h
    have hb (i : Fin b×Fin b) : |X n ω i.1 i.2|≤(ε/d)*n+R/d := by
      apply le_of_not_gt
      intro hi
      exact h (mem_iUnion.mpr ⟨i,n,hi⟩)
    have hh:=(matrix_norm_le_absolute_sum (X n ω)).trans (sum_le_sum (fun i _=>hb i))
    have hsum : (∑i : Fin b×Fin b,((ε/d)*(n:ℝ)+R/d))=((b*b:ℕ):ℝ)*((ε/d)*n+R/d) := by
      simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
    rw [hsum] at hh
    have hd1 : ((b*b:ℕ):ℝ)≤d:=by dsimp [d];linarith
    have hnn : 0≤(ε/d)*(n:ℝ)+R/d:=by positivity
    have hh2:=mul_le_mul_of_nonneg_right hd1 hnn
    have he : d*((ε/d)*(n:ℝ)+R/d)=ε*n+R := by field_simp <;> ring
    rw [he] at hh2
    exact hn.not_ge (hh.trans hh2)
  have hu:=conditional_finite_union_bound (fil 0) μ E hE (Ct*(R/d)^(1-p))
    (fun i=>ht i.1 i.2 (R/d) hRd)
  have hi:=condExp_mono (m:=fil 0) ((integrable_const (1:ℝ)).indicator hEall)
    ((integrable_const (1:ℝ)).indicator (MeasurableSet.iUnion hE))
    (ae_of_all μ (Set.indicator_le_indicator_of_subset hsub (fun _=>zero_le_one)))
  have he : (R/d)^(1-p)=d^(p-1)*R^(1-p) := by
    rw [Real.div_rpow hR0.le hd.le,div_eq_mul_inv,←Real.rpow_neg hd.le]
    rw [show -(1-p)=p-1 by ring]
    ring
  filter_upwards [hi,hu] with ω hi hu
  have hh:=hi.trans hu
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,he,C,mul_assoc,mul_left_comm,mul_comm] using hh

end GramCov.StableEstimates
