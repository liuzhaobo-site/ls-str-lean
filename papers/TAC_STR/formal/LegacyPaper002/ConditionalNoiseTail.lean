import LegacyPaper002.ConditionalUnion

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
namespace Paper002.Moment

noncomputable def noiseBad (lev a w : ℝ) : Prop := 0 < lev ∧ lev^(-a) < |w|

theorem noise_bad_markov (lev a w s : ℝ) (hlev : 0 ≤ lev) (hs : 0 < s) :
    ({u : ℝ | noiseBad lev a u}).indicator (fun _ => (1:ℝ)) w ≤ lev^(a*s)*|w|^s := by
  classical
  by_cases hb : noiseBad lev a w
  · rw [Set.indicator_of_mem (s:={u : ℝ | noiseBad lev a u}) hb]
    have hp := (show 0 < lev ∧ lev^(-a) < |w| from hb)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hp.1.le _) hp.2.le hs.le
    have hm := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hp.1.le (a*s))
    have he : lev^(a*s)*(lev^(-a))^s=1 := by
      rw [←Real.rpow_mul hp.1.le,←Real.rpow_add hp.1]
      convert Real.rpow_zero lev using 1 <;> ring
    rwa [he] at hm
  · rw [Set.indicator_of_notMem (s:={u : ℝ | noiseBad lev a u}) hb]
    exact mul_nonneg (Real.rpow_nonneg hlev _) (Real.rpow_nonneg (abs_nonneg _) _)

theorem conditional_noise_tail {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (lev w : Ω → ℝ) (a s K : ℝ) (hlevm : Measurable[m] lev) (hwm : Measurable w)
    (hlev : ∀ ω, 0 ≤ lev ω) (hlev1 : ∀ ω, lev ω ≤ 1) (ha : 0 ≤ a) (hs : 0 < s)
    (hw : Integrable (fun ω => |w ω|^s) μ)
    (hK : μ[fun ω => |w ω|^s | m] ≤ᵐ[μ] fun _ => K) :
    μ[({ω | noiseBad (lev ω) a (w ω)}).indicator (fun _ => (1:ℝ)) | m] ≤ᵐ[μ]
      fun ω => K*(lev ω)^(a*s) := by
  let f := fun ω => (lev ω)^(a*s)
  let g := fun ω => |w ω|^s
  let E := {ω | noiseBad (lev ω) a (w ω)}
  have hf : Measurable[m] f := hlevm.pow_const _
  have hf0 (ω : Ω) : 0 ≤ f ω := Real.rpow_nonneg (hlev ω) _
  have hf1 (ω : Ω) : f ω ≤ 1 := Real.rpow_le_one (hlev ω) (hlev1 ω) (mul_nonneg ha hs.le)
  have hfm : Measurable f := hf.mono hm le_rfl
  have hprod : Integrable (f*g) μ := hw.bdd_mul' hfm.aestronglyMeasurable
    (Eventually.of_forall (fun ω => by rw [Real.norm_of_nonneg (hf0 ω)];exact hf1 ω))
  have hE : MeasurableSet E := (measurableSet_lt measurable_const (hlevm.mono hm le_rfl)).inter
    (measurableSet_lt ((hlevm.mono hm le_rfl).pow_const (-a)) (continuous_abs.measurable.comp hwm))
  have hmono := condExp_mono (μ:=μ) (m:=m) ((integrable_const (1:ℝ)).indicator hE) hprod
    (Eventually.of_forall (fun ω => by
      simpa only [E,Set.indicator_apply,Set.mem_setOf_eq,Pi.mul_apply,f,g] using noise_bad_markov (lev ω) a (w ω) s (hlev ω) hs))
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ:=μ) hf.stronglyMeasurable hprod hw
  filter_upwards [hmono,hpull,hK] with ω hmo hpu hk
  rw [hpu] at hmo
  exact hmo.trans (by simpa only [Pi.mul_apply,mul_comm] using mul_le_mul_of_nonneg_left hk (hf0 ω))

theorem conditional_initial_bound {Ω : Type*} (m₀ m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm₀ : m₀ ≤ m) (hm : m ≤ mΩ)
    (f g : Ω → ℝ) (hg : Integrable g μ) (hgm : StronglyMeasurable[m₀] g)
    (hbound : μ[f | m] ≤ᵐ[μ] g) : μ[f | m₀] ≤ᵐ[μ] g := by
  have hmono := condExp_mono (μ:=μ) (m:=m₀) integrable_condExp hg hbound
  have ht := condExp_condExp_of_le (μ:=μ) (f:=f) hm₀ hm
  have hk := condExp_of_stronglyMeasurable (hm₀.trans hm) hgm hg
  filter_upwards [hmono,ht,EventuallyEq.of_eq hk] with ω hb ht hk
  simpa only [ht,hk] using hb

end Paper002.Moment
