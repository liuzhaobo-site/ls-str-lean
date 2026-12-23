import Paper.LSProbability
import Paper.StableCrossBorelCantelli
import Paper.TrackingMean

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace GramCov.TrackingEquivalence
open MeasureTheory Filter Asymptotics
open scoped ProbabilityTheory Topology BigOperators

theorem ae_exists_uniform_bound {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (x y : ℕ → Ω → ℝ) (hx : ∀ n, Measurable (x n)) (hy : ∀ n, Measurable (y n))
    (hp : ∀ η : ℝ, 0 < η → ∃ R : ℝ, 0 ≤ R ∧
      (fun _ => 1-η) ≤ᵐ[μ]
        μ[({ω | ∀ n, x n ω ≤ y n ω+R}.indicator (fun _ => (1:ℝ))) | m]) :
    ∀ᵐ ω ∂μ, ∃ R : ℕ, ∀ n, x n ω ≤ y n ω+(R:ℝ) := by
  classical
  let G : ℝ → Set Ω := fun R => {ω | ∀ n, x n ω ≤ y n ω+R}
  have hG (R : ℝ) : MeasurableSet (G R) := by
    simp only [G,Set.setOf_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le (hx n) ((hy n).add_const R)
  let E : Set Ω := {ω | ¬ ∃ R : ℕ, ω ∈ G R}
  have hE : MeasurableSet E := by
    have he : E = (⋃ R : ℕ, G R)ᶜ := by ext ω; simp [E]
    rw [he]
    exact (MeasurableSet.iUnion fun R : ℕ => hG R).compl
  have hb (η : ℝ) (hη : 0 < η) : μ E ≤ ENNReal.ofReal η := by
    obtain ⟨R,hR,hpR⟩ := hp η hη
    obtain ⟨K,hK⟩ := exists_nat_ge R
    have hsub : E ⊆ (G R)ᶜ := by
      intro ω hω hωG
      apply hω
      exact ⟨K,fun n => (hωG n).trans (add_le_add_left hK _)⟩
    have hgi : Integrable ((G R).indicator (fun _ => (1:ℝ))) μ :=
      (integrable_const 1).indicator (hG R)
    have hcomp : (G R)ᶜ.indicator (fun _ => (1:ℝ)) =
        (fun _ => (1:ℝ))-(G R).indicator (fun _ => (1:ℝ)) := by
      funext ω
      by_cases h : ω ∈ G R <;> simp [h]
    have hbad : μ[((G R)ᶜ.indicator (fun _ => (1:ℝ))) | m] ≤ᵐ[μ] fun _ => η := by
      rw [hcomp]
      filter_upwards [hpR,condExp_sub (integrable_const (1:ℝ)) hgi m] with ω hω he
      simp only [Pi.sub_apply,condExp_const hm] at he
      rw [he]
      linarith
    exact (measure_mono hsub).trans
      (GramCov.StableEstimates.measure_le_of_conditional_event_bound m μ hm _ (hG R).compl η hbad)
  have hz : μ E = 0 := by
    have hreal : (μ E).toReal ≤ 0 := by
      apply le_of_forall_pos_le_add
      intro η hη
      simpa only [ENNReal.toReal_ofReal hη.le,zero_add] using
        (ENNReal.toReal_le_toReal (measure_ne_top μ E) ENNReal.ofReal_ne_top).mpr (hb η hη)
    have he : (μ E).toReal = 0 := le_antisymm hreal ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff (μ E)).mp he).resolve_right (measure_ne_top μ E)
  have hae : ∀ᵐ ω ∂μ, ω ∉ E := by simpa only [ae_iff,not_not] using hz
  filter_upwards [hae] with ω hω
  simpa only [E,Set.mem_setOf_eq,not_not,G] using hω

theorem predictable_cross_relative_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (e w : ℕ → Ω → ℝ) (v : ℝ) (hv : 0 < v)
    (he : ∀ n, Measurable[F n] (e n))
    (hw : ∀ n, Measurable[F (n+1)] (w n))
    (hmean : ∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ n, μ[(fun ω => w n ω^2) | F n] =ᵐ[μ] fun _ => v) :
    ∀ᵐ ω ∂μ, ∃ R : ℕ, ∀ n,
      |∑ j ∈ Finset.range n, 2*e j ω*w j ω| ≤
        (1/2:ℝ)*(∑ j ∈ Finset.range n, e j ω^2)+(R:ℝ) := by
  apply @ae_exists_uniform_bound Ω (F 0) mΩ μ inferInstance (F.le 0)
    (fun n ω => |∑ j ∈ Finset.range n, 2*e j ω*w j ω|)
    (fun n ω => (1/2:ℝ)*∑ j ∈ Finset.range n, e j ω^2)
  · intro n
    exact continuous_abs.measurable.comp (Finset.measurable_fun_sum (Finset.range n) fun j _ =>
      (measurable_const.mul ((he j).mono (F.le j) le_rfl)).mul
        ((hw j).mono (F.le (j+1)) le_rfl))
  · intro n
    exact measurable_const.mul (Finset.measurable_fun_sum (Finset.range n) fun j _ =>
      ((he j).mono (F.le j) le_rfl).pow_const 2)
  · intro η hη
    obtain ⟨R,hR,hp⟩ := GramCov.PredictableClock.ls_cross_high_probability μ v (1/2) η hv
      (by norm_num) hη
    refine ⟨R,hR,?_⟩
    simpa only [add_zero,div_one] using
      hp F e (fun _ _ => 0) w he (fun _ => measurable_const)
        (fun _ _ => le_rfl) hw hmean hvar

theorem residual_rate_of_tracking_mean (e w : ℕ → ℝ) (v R : ℝ)
    (hR : ∀ N, |∑ j ∈ Finset.range N, 2*e j*w j| ≤
      (1/2:ℝ)*(∑ j ∈ Finset.range N, e j^2)+R)
    (hw : Tendsto (fun N => (∑ j ∈ Finset.range N, w j^2)/(N:ℝ)) atTop (𝓝 v))
    (ht : Tendsto (fun N => (∑ j ∈ Finset.range N, (e j+w j)^2)/(N:ℝ)) atTop (𝓝 v)) :
    (fun N => ∑ j ∈ Finset.range N, e j^2) =o[atTop] (fun N => (N:ℝ)) := by
  have hlim : Tendsto (fun N => 2*((∑ j ∈ Finset.range N, (e j+w j)^2)/(N:ℝ)-
      (∑ j ∈ Finset.range N, w j^2)/(N:ℝ)+R/(N:ℝ))) atTop (𝓝 0) := by
    have hh := (ht.sub hw).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun N : ℕ => R/(N:ℝ)) atTop (𝓝 0))
    simpa using hh.const_mul 2
  have hnorm : Tendsto (fun N => (∑ j ∈ Finset.range N, e j^2)/(N:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun N => by positivity) _ hlim
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
    have hs : (∑ j ∈ Finset.range N, (e j+w j)^2) =
        (∑ j ∈ Finset.range N, e j^2)+(∑ j ∈ Finset.range N, 2*e j*w j)+
        (∑ j ∈ Finset.range N, w j^2) := by
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hb := neg_abs_le (∑ j ∈ Finset.range N, 2*e j*w j)
    have hc := hR N
    apply (div_le_iff₀ hNp).mpr
    field_simp
    nlinarith
  apply (isLittleO_iff_tendsto (fun N hN => ?_)).mpr hnorm
  have : N=0 := by exact_mod_cast hN
  simp [this]

end GramCov.TrackingEquivalence
