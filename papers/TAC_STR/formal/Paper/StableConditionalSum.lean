import Paper.StableMaximal
set_option autoImplicit false
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

theorem positive_weighted_sum_bound {Ω ι : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] [Countable ι] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (s : Finset ι) (a : ι→ℝ) (ha : ∀i∈s,0≤a i)
    (X : ι→Ω→ℝ) (hX : ∀i,Measurable (X i)) (hX0 : ∀i ω,0≤X i ω)
    (B : Ω→ℝ)
    (hbound : ∀i∈s,positiveConditionalMoment m μ (fun ω=>ENNReal.ofReal (X i ω))≤ᵐ[μ]
      fun ω=>ENNReal.ofReal (B ω)) :
    positiveConditionalMoment m μ (fun ω=>ENNReal.ofReal (∑i∈s,a i*X i ω))≤ᵐ[μ]
      fun ω=>ENNReal.ofReal ((∑i∈s,a i)*B ω) := by
  classical
  let Y:=fun i ω=>ENNReal.ofReal (a i)*ENNReal.ofReal (X i ω)
  have hYm (i : ι) : Measurable (Y i):=measurable_const.mul (hX i).ennreal_ofReal
  have heq : (fun ω=>ENNReal.ofReal (∑i∈s,a i*X i ω))=(fun ω=>∑i∈s,Y i ω) := by
    funext ω
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi=>mul_nonneg (ha i hi) (hX0 i ω))]
    exact sum_congr rfl (fun i hi=>ENNReal.ofReal_mul (ha i hi))
  rw [heq]
  have hs:=positive_moment_finset_sum s m μ hm Y hYm
  have hp : ∀ᵐω∂μ,∀i,positiveConditionalMoment m μ (Y i) ω=
      ENNReal.ofReal (a i)*positiveConditionalMoment m μ (fun x=>ENNReal.ofReal (X i x)) ω := by
    apply ae_all_iff.mpr
    intro i
    exact positive_moment_pullout m μ hm _ (fun _=>ENNReal.ofReal (a i))
      (hX i).ennreal_ofReal measurable_const
  have hb : ∀ᵐω∂μ,∀i∈s,positiveConditionalMoment m μ (fun x=>ENNReal.ofReal (X i x)) ω≤ENNReal.ofReal (B ω) := by
    exact ae_all_iff.mpr (fun i=>ae_all_iff.mpr (fun hi=>hbound i hi))
  filter_upwards [hs,hp,hb] with ω hs hp hb
  rw [hs]
  calc
    _≤∑i∈s,ENNReal.ofReal (a i)*ENNReal.ofReal (B ω) := by
      apply sum_le_sum
      intro i hi
      rw [hp]
      exact mul_le_mul_left' (hb i hi) _
    _=ENNReal.ofReal ((∑i∈s,a i)*B ω) := by
      rw [←sum_mul,←ENNReal.ofReal_sum_of_nonneg ha,←ENNReal.ofReal_mul (sum_nonneg ha)]

end GramCov.StableEstimates
