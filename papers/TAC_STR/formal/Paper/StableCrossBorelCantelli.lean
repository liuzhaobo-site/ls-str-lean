import Paper.StableCrossTail
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix Finset MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped BigOperators ProbabilityTheory ENNReal Topology
namespace GramCov.StableEstimates

theorem measure_le_of_conditional_event_bound {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m≤mΩ)
    (E : Set Ω) (hE : MeasurableSet E) (B : ℝ)
    (hb : μ[E.indicator (fun _=>(1:ℝ))|m]≤ᵐ[μ]fun _=>B) : μ E≤ENNReal.ofReal B := by
  have hi:=integral_mono_ae (μ:=μ) integrable_condExp (integrable_const B) hb
  rw [integral_condExp hm,integral_indicator hE,setIntegral_const] at hi
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,smul_eq_mul,mul_one,one_mul] at hi
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ E)]
  exact ENNReal.ofReal_le_ofReal hi

theorem dyadic_moment_geometric (K γ : ℝ) (k : ℕ) :
    K*(2^k : ℕ)/((2:ℝ)^((k:ℝ)*γ))^2=K*((2:ℝ)^(1-2*γ))^k := by
  have h2 : (0:ℝ)<2:=by norm_num
  have hpow : ((2:ℝ)^((k:ℝ)*γ))^2=(2:ℝ)^((k:ℝ)*(2*γ)) := by
    rw [←Real.rpow_two,←Real.rpow_mul (by positivity : (0:ℝ)≤2)]
    congr 1
    ring
  rw [hpow]
  push_cast
  rw [show (2:ℝ)^k=(2:ℝ)^(k:ℝ) from (Real.rpow_natCast 2 k).symm]
  rw [mul_div_assoc,←Real.rpow_sub h2]
  rw [←Real.rpow_natCast ((2:ℝ)^(1-2*γ)) k,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  congr 2
  ring

-- main.tex424: ordinary Borel–Cantelli from the actual conditional maximal second moment.
theorem dyadic_maximal_eventually_bound {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m≤mΩ)
    (X : ℕ→Ω→ℝ) (hX : ∀t,Measurable (X t)) (K γ : ℝ) (hK : 0≤K) (hγ : 1/2<γ)
    (hmax : ∀N,positiveConditionalMoment m μ
      (fun ω=>ENNReal.ofReal ((Doob.runMax X N ω)^2))≤ᵐ[μ]fun _=>ENNReal.ofReal (K*N)) :
    ∀ᵐω∂μ,∀ᶠk : ℕ in atTop,
      Doob.runMax X (2^k) ω≤(2:ℝ)^((k:ℝ)*γ) := by
  let q:=(2:ℝ)^(1-2*γ)
  have hq0 : 0≤q:=Real.rpow_nonneg (by norm_num) _
  have hq1 : q<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let E:=fun k : ℕ=>{ω|(2:ℝ)^((k:ℝ)*γ)<Doob.runMax X (2^k) ω}
  have hE (k : ℕ) : MeasurableSet (E k):=measurableSet_lt measurable_const
    (Finset.measurable_range_sup'' (fun t _=>hX t))
  have hb (k : ℕ) : μ (E k)≤ENNReal.ofReal (K*q^k) := by
    have hh:=conditional_max_square_tail m μ hm X hX K hK hmax (2^k)
      ((2:ℝ)^((k:ℝ)*γ)) (by positivity)
    have ht:=measure_le_of_conditional_event_bound m μ hm (E k) (hE k)
      (K*(2^k : ℕ)/((2:ℝ)^((k:ℝ)*γ))^2) hh
    simpa only [dyadic_moment_geometric,q] using ht
  have hs : (∑'k : ℕ,μ (E k))≠∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum hb)
    exact ((summable_geometric_of_lt_one hq0 hq1).mul_left K).tsum_ofReal_lt_top
  have hbc:=MeasureTheory.ae_eventually_notMem hs
  simpa only [E,Set.mem_setOf_eq,not_lt] using hbc

end GramCov.StableEstimates
