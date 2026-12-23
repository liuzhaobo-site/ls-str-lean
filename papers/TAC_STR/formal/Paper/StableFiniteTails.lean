import Paper.StableFrobenius
import LegacyPaper002.ConditionalUnion
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

theorem conditional_finite_union_bound {Ω ι : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : ι→Set Ω) (hE : ∀i,MeasurableSet (E i)) (B : ℝ)
    (hb : ∀i,μ[(E i).indicator (fun _=>(1:ℝ))|m]≤ᵐ[μ]fun _=>B) :
    μ[(⋃i,E i).indicator (fun _=>(1:ℝ))|m]≤ᵐ[μ]fun _=>(Fintype.card ι : ℝ)*B := by
  classical
  have hu:=MeasurableSet.iUnion hE
  have hI (i : ι) : Integrable ((E i).indicator (fun _=>(1:ℝ))) μ := (integrable_const _).indicator (hE i)
  have hs:=condExp_finset_sum (s:=univ) (fun i _=>hI i) m
  have hfun : (∑i : ι,(E i).indicator (fun _=>(1:ℝ)))=
      (fun ω=>∑i : ι,(E i).indicator (fun _=>(1:ℝ)) ω) := by
    funext ω
    simp only [Finset.sum_apply]
  rw [hfun] at hs
  have hIU : Integrable ((⋃i,E i).indicator (fun _=>(1:ℝ))) μ := (integrable_const _).indicator hu
  have hmono:=condExp_mono (m:=m) hIU
    (integrable_finset_sum univ (fun i _=>hI i)) (ae_of_all μ (fun ω=>by
      by_cases hω : ω∈⋃i,E i
      · obtain ⟨i,hi⟩:=mem_iUnion.mp hω
        rw [indicator_of_mem hω]
        have hh:=single_le_sum (f:=fun j : ι=>(E j).indicator (fun _=>(1:ℝ)) ω)
          (fun _ _=>indicator_nonneg (fun _ _=>zero_le_one) _) (mem_univ i)
        simpa only [indicator_of_mem hi] using hh
      · rw [indicator_of_notMem hω]
        exact sum_nonneg (fun _ _=>indicator_nonneg (fun _ _=>zero_le_one) _)))
  filter_upwards [hmono,hs,ae_all_iff.mpr hb] with ω hm hs hb
  rw [hs] at hm
  have hsum : (∑i : ι,(μ[(E i).indicator (fun _=>(1:ℝ))|m]) ω)≤∑i : ι,B :=
    sum_le_sum (fun i _=>hb i)
  exact hm.trans (by simpa only [Finset.sum_apply,sum_const,card_univ,nsmul_eq_mul] using hsum)

theorem matrix_norm_le_absolute_sum {b d : ℕ} (X : Matrix (Fin b) (Fin d) ℝ) :
    ‖matrixEuclidean X‖≤∑i : Fin b×Fin d,|X i.1 i.2| := by
  classical
  have he : matrixEuclidean X=∑i : Fin b×Fin d,WithLp.toLp 2 (Pi.single i (X i.1 i.2)) := by
    change (WithLp.linearEquiv 2 ℝ ((Fin b×Fin d)→ℝ)).symm (fun i=>X i.1 i.2)=
      ∑i : Fin b×Fin d,(WithLp.linearEquiv 2 ℝ ((Fin b×Fin d)→ℝ)).symm (Pi.single i (X i.1 i.2))
    rw [←map_sum]
    congr 1
    ext i
    simp
  rw [he]
  exact (norm_sum_le _ _).trans_eq (by simp only [PiLp.norm_toLp_single,Real.norm_eq_abs])

theorem matrix_frobenius_measurable {Ω : Type*} [MeasurableSpace Ω] {b d : ℕ}
    (X : Ω→Matrix (Fin b) (Fin d) ℝ) (hX : ∀i j,Measurable (fun ω=>X ω i j)) :
    Measurable (fun ω=>‖matrixEuclidean (X ω)‖) :=
  (((PiLp.continuous_toLp 2 (fun _ : Fin b×Fin d=>ℝ)).measurable.comp
    (measurable_pi_lambda _ (fun i=>hX i.1 i.2))).norm)

end GramCov.StableEstimates
