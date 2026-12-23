import LegacyPaper002.NoiseReplacement
import LegacyPaper002.PositiveMomentTools
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace GramCov.GlobalActual
open MeasureTheory ProbabilityTheory Filter Paper002 Paper002.Moment
open scoped ProbabilityTheory ENNReal

-- main.tex:174-177. Bounded predictable shifts are the local integrable stages of the actual unbounded finite residual identity.
theorem bounded_predictable_square_shift {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (X w : Ω→ℝ) (hX : Measurable[m] X) (hw : Measurable w)
    (hiw : Integrable w μ) (hiw2 : Integrable (fun ω=>w ω^2) μ)
    (K κ : ℝ) (hb : ∀ω,‖X ω‖≤K)
    (hmean : μ[w|m]=ᵐ[μ]fun _=>0) (hvar : μ[(fun ω=>w ω^2)|m]=ᵐ[μ]fun _=>κ) :
    positiveConditionalMoment m μ (fun ω=>ENNReal.ofReal ((X ω+w ω)^2))=ᵐ[μ]
      (fun ω=>ENNReal.ofReal ((X ω)^2+κ)) := by
  have hXa : Measurable X:=hX.mono hm le_rfl
  have hiX2 : Integrable (fun ω=>X ω^2) μ:=(integrable_const (K^2)).mono'
    (hXa.pow_const 2).aestronglyMeasurable (ae_of_all μ fun ω=>by
      simpa only [norm_pow] using pow_le_pow_left₀ (norm_nonneg (X ω)) (hb ω) 2)
  have hiXw : Integrable (fun ω=>X ω*w ω) μ:=hiw.bdd_mul hXa.aestronglyMeasurable ⟨K,hb⟩
  have heq : (fun ω=>(X ω+w ω)^2)=(fun ω=>(X ω)^2+2*(X ω*w ω))+(fun ω=>(w ω)^2):=by
    funext ω
    dsimp only [Pi.add_apply]
    ring
  have hi : Integrable (fun ω=>(X ω+w ω)^2) μ:=by
    rw [heq]
    exact (hiX2.add (hiXw.const_mul 2)).add hiw2
  have hscale : μ[(fun ω=>2*(X ω*w ω))|m]=ᵐ[μ]fun ω=>2*(μ[(fun ω=>X ω*w ω)|m]) ω:=by
    simpa only [Pi.smul_apply,smul_eq_mul] using condExp_smul (μ:=μ) (2:ℝ) (fun ω=>X ω*w ω) m
  have hcross:=condExp_mul_of_stronglyMeasurable_left hX.stronglyMeasurable hiXw hiw
  have hXX:=condExp_of_stronglyMeasurable hm (hX.pow_const 2).stronglyMeasurable hiX2
  have hCE : μ[(fun ω=>(X ω+w ω)^2)|m]=ᵐ[μ]fun ω=>X ω^2+κ:=by
    rw [heq]
    filter_upwards [condExp_add (μ:=μ) (hiX2.add (hiXw.const_mul 2)) hiw2 m,
      condExp_add (μ:=μ) hiX2 (hiXw.const_mul 2) m,hscale,hcross,hmean,hvar] with ω hAdd2 hAdd1 hScale hCross hm hv
    dsimp only [Pi.add_apply,Pi.mul_apply] at hAdd2 hAdd1 hCross
    change (μ[((fun x=>X x^2)+(fun x=>2*(X x*w x)))+(fun x=>w x^2)|m]) ω=X ω^2+κ
    have hCross' : (μ[(fun x=>X x*w x)|m]) ω=X ω*(μ[w|m]) ω:=hCross
    rw [hAdd2,hAdd1,hXX,hScale,hCross',hm,hv]
    ring
  have hp:=positive_moment_ofReal m μ hm (fun ω=>(X ω+w ω)^2) ((hXa.add hw).pow_const 2) hi
    (ae_of_all μ fun _=>sq_nonneg _)
  filter_upwards [hp,hCE] with ω hp he
  rw [hp,he]

-- Every finite predictable residual is covered by its base-measurable bounded pieces; no global residual L2 hypothesis is introduced.
theorem finite_predictable_square_shift {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (X w : Ω→ℝ) (hX : Measurable[m] X) (hw : Measurable w)
    (hiw : Integrable w μ) (hiw2 : Integrable (fun ω=>w ω^2) μ) (κ : ℝ)
    (hmean : μ[w|m]=ᵐ[μ]fun _=>0) (hvar : μ[(fun ω=>w ω^2)|m]=ᵐ[μ]fun _=>κ) :
    positiveConditionalMoment m μ (fun ω=>ENNReal.ofReal ((X ω+w ω)^2))=ᵐ[μ]
      (fun ω=>ENNReal.ofReal ((X ω)^2+κ)) := by
  classical
  let f:=fun ω=>ENNReal.ofReal ((X ω+w ω)^2)
  have hXa : Measurable X:=hX.mono hm le_rfl
  have hf : Measurable f:=((hXa.add hw).pow_const 2).ennreal_ofReal
  have hlocal (n : ℕ) : ∀ᵐω∂μ,‖X ω‖≤n→positiveConditionalMoment m μ f ω=ENNReal.ofReal (X ω^2+κ):=by
    let E : Set Ω:={ω|‖X ω‖≤n}
    have hE : MeasurableSet[m] E:=by
      letI : MeasurableSpace Ω:=m
      exact measurableSet_le hX.norm measurable_const
    let Xn:=E.indicator X
    have hXn : Measurable[m] Xn:=hX.indicator hE
    have hbn (ω : Ω) : ‖Xn ω‖≤n:=by
      by_cases he : ω∈E
      · simpa only [Xn,Set.indicator_of_mem he] using he
      · simp only [Xn,Set.indicator_of_notMem he,norm_zero];exact Nat.cast_nonneg n
    let fn:=fun ω=>ENNReal.ofReal ((Xn ω+w ω)^2)
    have hfn : Measurable fn:=(((hXn.mono hm le_rfl).add hw).pow_const 2).ennreal_ofReal
    let W : Ω→ℝ≥0∞:=E.indicator (fun _=>1)
    have hW : Measurable[m] W:=by
      letI : MeasurableSpace Ω:=m
      exact measurable_const.indicator hE
    have heq : (fun ω=>W ω*f ω)=(fun ω=>W ω*fn ω):=by
      funext ω
      by_cases he : ω∈E <;> simp [W,Xn,fn,f,he]
    have ha:=positive_moment_pullout m μ hm f W hf hW
    have hc:=positive_moment_pullout m μ hm fn W hfn hW
    rw [heq] at ha
    have hb:=bounded_predictable_square_shift m μ hm Xn w hXn hw hiw hiw2 (n:ℝ) κ hbn hmean hvar
    filter_upwards [ha,hc,hb] with ω ha hc hb
    intro he
    have hEn : ω∈E:=he
    have hid : positiveConditionalMoment m μ f ω=positiveConditionalMoment m μ fn ω:=by
      simpa only [W,Set.indicator_of_mem hEn,one_mul] using ha.symm.trans hc
    rw [hid,hb]
    simp only [Xn,Set.indicator_of_mem hEn]
  filter_upwards [ae_all_iff.mpr hlocal] with ω hω
  obtain ⟨n,hn⟩:=exists_nat_ge ‖X ω‖
  exact hω n hn

end GramCov.GlobalActual
