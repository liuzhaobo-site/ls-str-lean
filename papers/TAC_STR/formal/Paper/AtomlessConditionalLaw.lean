import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Tactic.Linarith
set_option autoImplicit false
set_option maxHeartbeats 1500000
open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory ENNReal
namespace GramCov.Defined

noncomputable def sourceConditionalLaw {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (w : Ω→ℝ) :
    @Kernel Ω ℝ m inferInstance :=
  @condDistrib Ω Ω ℝ _ _ _ mΩ m w id μ _

theorem atomless_conditional_law_avoids_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m≤mΩ)
    (w z : Ω→ℝ) (hw : Measurable[mΩ] w) (hz : Measurable[m] z)
    (hatom : ∀ᵐω∂μ,NoAtoms (@sourceConditionalLaw Ω mΩ μ inferInstance m w ω)) :
    ∀ᵐω∂μ,w ω≠z ω := by
  classical
  let S : Set Ω:={ω | w ω=z ω}
  have hS : MeasurableSet[mΩ] S:=measurableSet_eq_fun hw (hz.mono hm le_rfl)
  let f : Ω×ℝ→ℝ:=({x | x.2=z x.1}:Set (Ω×ℝ)).indicator (fun _=>(1:ℝ))
  have hf : @StronglyMeasurable (Ω×ℝ) ℝ _ (m.prod inferInstance) f:=
    stronglyMeasurable_const.indicator (measurableSet_eq_fun measurable_snd (hz.comp measurable_fst))
  have hfeq : (fun ω=>f (id ω,w ω))=S.indicator (fun _=>(1:ℝ)):=rfl
  have hi : Integrable (fun ω=>f (id ω,w ω)) μ:=by
    rw [hfeq]
    exact (integrable_const _).indicator hS
  have hce:=condExp_prod_ae_eq_integral_condDistrib (X:=id) (Y:=w) (mβ:=m) (f:=f)
    (measurable_id'' hm) hw.aemeasurable hf hi
  have hc0 : μ[S.indicator (fun _=>(1:ℝ))|m]=ᵐ[μ]fun _=>0:=by
    filter_upwards [hce,hatom] with ω hc ha
    letI : NoAtoms (@sourceConditionalLaw Ω mΩ μ inferInstance m w ω):=ha
    have hz0 : (∫y,f (ω,y)∂@sourceConditionalLaw Ω mΩ μ inferInstance m w ω)=0:=by
      change (∫y,({z ω}:Set ℝ).indicator (fun _=>(1:ℝ)) y∂@sourceConditionalLaw Ω mΩ μ inferInstance m w ω)=0
      rw [integral_indicator (measurableSet_singleton _)]
      simp
    simpa only [MeasurableSpace.comap_id,hfeq,sourceConditionalLaw] using hc.trans hz0
  have hiS : Integrable (S.indicator (fun _=>(1:ℝ))) μ:=(integrable_const _).indicator hS
  have hInt : (∫ω,S.indicator (fun _=>(1:ℝ)) ω∂μ)=0:=by
    rw [←integral_condExp hm]
    exact (integral_congr_ae hc0).trans (integral_zero Ω ℝ)
  have hAE : S.indicator (fun _=>(1:ℝ))=ᵐ[μ]0:=
    (integral_eq_zero_iff_of_nonneg (fun ω=>by by_cases hs:ω∈S <;> simp [hs]) hiS).mp hInt
  filter_upwards [hAE] with ω hω
  intro hwz
  have hs : ω∈S:=hwz
  rw [Set.indicator_of_mem hs] at hω
  norm_num at hω

theorem atomless_affine_preserves_nonzero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m≤mΩ)
    (w a b g : Ω→ℝ) (hw : Measurable[mΩ] w)
    (ha : Measurable[m] a) (hb : Measurable[m] b)
    (hatom : ∀ᵐω∂μ,NoAtoms (@sourceConditionalLaw Ω mΩ μ inferInstance m w ω))
    (hg : ∀ᵐω∂μ,g ω≠0) (hunchanged : ∀ω,b ω=0→a ω=g ω) :
    ∀ᵐω∂μ,a ω+b ω*w ω≠0 := by
  have havoid:=@atomless_conditional_law_avoids_predictable Ω mΩ μ inferInstance m hm w (fun ω=>-a ω/b ω) hw (ha.neg.div hb) hatom
  filter_upwards [havoid,hg] with ω hwz hgn
  intro he
  by_cases hbo : b ω=0
  · rw [hbo,zero_mul,add_zero,hunchanged ω hbo] at he
    exact hgn he
  · apply hwz
    apply (eq_div_iff hbo).mpr
    nlinarith only [he]
end GramCov.Defined
