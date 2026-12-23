import Paper.MatrixMaxSource
import Mathlib.MeasureTheory.Function.Floor


set_option autoImplicit false
namespace GramCov
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology ENNReal

theorem matrixmax_conditional_random_threshold {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable X) (a : Ω → ℝ) (ha : Measurable[m] a)
    (ha0 : ∀ ω,0<a ω) (K : ℝ) (hK : 0≤K)
    (hbound : Paper002.positiveConditionalMoment m μ X≤ᵐ[μ] fun _ => ENNReal.ofReal K)
    (E : Set Ω) (hE : MeasurableSet E) (hsub : ∀ ω,ω∈E → ENNReal.ofReal (a ω)≤X ω) :
    μ[E.indicator (fun _ => (1:ℝ)) | m]≤ᵐ[μ] fun ω => K/a ω := by
  classical
  let W : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal ((a ω)⁻¹)
  let Y : Ω → ℝ≥0∞ := fun ω => W ω*X ω
  have hW : Measurable[m] W := ha.inv.ennreal_ofReal
  have hY : Measurable Y := (hW.mono hm le_rfl).mul hX
  let T := Y ⁻¹' Set.Ici (1:ℝ≥0∞)
  have hT : MeasurableSet T := hY measurableSet_Ici
  have hET : E⊆T := by
    intro ω hω
    have h := mul_le_mul_left' (hsub ω hω) (W ω)
    have he : W ω*ENNReal.ofReal (a ω)=1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (ha0 ω).le),inv_mul_cancel₀ (ha0 ω).ne',ENNReal.ofReal_one]
    rw [he] at h
    exact h
  have hind : E.indicator (fun _ => (1:ℝ))≤T.indicator (fun _ => (1:ℝ)) := by
    intro ω
    by_cases hω : ω∈E
    · rw [Set.indicator_of_mem hω,Set.indicator_of_mem (hET hω)]
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hmono := condExp_mono (μ := μ) (m := m)
    ((integrable_const (1:ℝ)).indicator hE) ((integrable_const (1:ℝ)).indicator hT) (ae_of_all μ hind)
  have htail := Paper002.positive_law_tail m μ hm Y hY (1:ℝ≥0∞)
  have hpull := Paper002.Moment.positive_moment_pullout m μ hm X W hX hW
  filter_upwards [hmono,htail,hpull,hbound] with ω hmono htail hpull hbound
  have hmoment : Paper002.positiveConditionalMoment m μ Y ω≤ENNReal.ofReal (K/a ω) := by
    rw [hpull]
    apply (mul_le_mul_left' hbound (W ω)).trans_eq
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (ha0 ω).le)]
    congr 1
    ring
  apply hmono.trans
  rw [← htail]
  have h := Paper002.positive_conditional_markov m μ Y ω 1 (K/a ω) zero_lt_one
    (div_nonneg hK (ha0 ω).le) hmoment
  simpa only [ENNReal.ofReal_one,div_one] using h

theorem matrixmax_actual_whitened_random_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (B : Ω → Mat d) (hBm : Measurable[F 0] B) (hB : ∀ ω,(B ω).PosDef)
    (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1)))
    (τ : Ω → ℕ) (hτ : Measurable[F 0] τ) (K s Cs : ℝ)
    (hK : 0≤K) (hs : 2<s) (hCs : 0≤Cs) (δ : Ω → ℝ)
    (hδm : Measurable[F 0] δ) (hδ : ∀ ω,0<δ ω)
    (hbudget : ∀ ω,(∑ j ∈ Finset.range (τ ω),vecMulVec (v j ω) (v j ω))≤K • B ω)
    (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
    (hhigh : ∀ j,Paper002.positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cs) :
    μ[({ω | ∃ t : ℕ,t≤τ ω ∧ δ ω≤‖WithLp.toLp 2 (Paper002.Moment.inverseSqrt (B ω) *ᵥ
      Paper002.Moment.predictableSum v w t ω)‖}).indicator (fun _ => (1:ℝ)) | F 0]≤ᵐ[μ]
      fun ω => (Paper002.Moment.vectorConstant d s (1+Cs) Cs*(d:ℝ)^(s/2))*K^(s/2)/(δ ω)^s := by
  let C : Ω → Mat d := fun ω => Paper002.Moment.inverseSqrt (B ω)
  have hC : Measurable[F 0] C := Paper002.Moment.inverse_sqrt_measurable (mΩ := F 0) B hBm hB
  let N := Paper002.Moment.predictableSum v w
  have hNm (t : ℕ) : Measurable (N t) := by
    have h := Finset.measurable_sum (Finset.range t) (fun j _ =>
      ((hw j).mono (F.le (j+1)) le_rfl).smul ((hv j).mono (F.le j) le_rfl))
    simpa only [N,Paper002.Moment.predictableSum,Finset.sum_apply] using h
  have hwhitem (t : ℕ) := Paper002.Moment.euclidean_norm_measurable _
    (Paper002.measurable_matrix_mulVec d C (N t) (hC.mono (F.le 0) le_rfl) (hNm t))
  let u := matrixmaxRetainedWhitened C v τ
  have hu (j : ℕ) : Measurable[F j] (u j) := matrixmax_retained_whitened_measurable F C hC v hv τ hτ j
  let U : ℕ → Ω → Vec d := fun n ω => C ω *ᵥ N (min n (τ ω)) ω
  have hU (n : ℕ) : Measurable (U n) := by
    have h := Finset.measurable_sum (Finset.range n) (fun j _ =>
      ((hw j).mono (F.le (j+1)) le_rfl).smul ((hu j).mono (F.le j) le_rfl))
    have he : U n=(fun ω => Paper002.Moment.predictableSum u w n ω) := by
      funext ω
      exact (matrixmax_retained_whitened_sum C v τ w n ω).symm
    rw [he]
    simpa only [Paper002.Moment.predictableSum,Finset.sum_apply] using h
  let X : Ω → ℝ≥0∞ := fun ω => ⨆ n : ℕ,ENNReal.ofReal (‖WithLp.toLp 2 (U n ω)‖^s)
  have hX : Measurable X := Measurable.iSup (fun n =>
    ((Paper002.Moment.euclidean_norm_measurable _ (hU n)).pow_const s).ennreal_ofReal)
  have hsecond (j : ℕ) := matrixmax_conditional_second_from_high (F j) μ (F.le j) (w (j+1))
    ((hw j).mono (F.le (j+1)) le_rfl) s Cs hs hCs (hhigh j)
  have hm := matrixmax_actual_whitened_score_moment μ F B hBm hB v hv w hw τ hτ K s (1+Cs) Cs
    hs (by positivity) hCs hbudget hmean hsecond hhigh
  have hconst : 0≤Paper002.Moment.vectorConstant d s (1+Cs) Cs*((d:ℝ)*K)^(s/2) := by
    have hp := (Paper002.Moment.maximal_constant_pos hs (show 0≤1+Cs by positivity) hCs).le
    dsimp only [Paper002.Moment.vectorConstant]
    positivity
  let E := {ω | ∃ t : ℕ,t≤τ ω ∧ δ ω≤‖WithLp.toLp 2 (C ω *ᵥ N t ω)‖}
  have hE : MeasurableSet E := by
    simp only [E,Set.setOf_exists,Set.setOf_and]
    exact MeasurableSet.iUnion (fun t =>
      (measurableSet_le measurable_const (hτ.mono (F.le 0) le_rfl)).inter
        (measurableSet_le (hδm.mono (F.le 0) le_rfl) (hwhitem t)))
  have hsub (ω : Ω) (hω : ω∈E) : ENNReal.ofReal ((δ ω)^s)≤X ω := by
    obtain ⟨t,ht,hval⟩ := hω
    have h := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hδ ω).le hval (by linarith : 0≤s))
    apply h.trans
    apply le_iSup_of_le t
    simp only [U,min_eq_left ht]
    exact le_rfl
  have htail := matrixmax_conditional_random_threshold (F 0) μ (F.le 0) X hX
    (fun ω => (δ ω)^s) (hδm.pow_const s) (fun ω => Real.rpow_pos_of_pos (hδ ω) s) _ hconst hm E hE hsub
  simpa only [Real.mul_rpow (Nat.cast_nonneg d) hK,mul_assoc] using htail

end GramCov

set_option autoImplicit false
namespace GramCov
open Real MeasureTheory Filter Set
open scoped BigOperators Topology

noncomputable def matrixmaxLayerCutoff (D C H L : ℝ) : ℕ :=
  ⌈(D/Real.log 2)*Real.log (1+C*H/L)⌉₊

theorem matrixmax_layer_cutoff_explicit (D C H L : ℝ)
    (hD : 0<D) (hC : 0≤C) (hH : 0<H) (hL : 0<L) :
    let k₀ : ℕ := matrixmaxLayerCutoff D C H L;
      (k₀:ℝ)≤(D/Real.log 2)*(Real.log (max 1 C)+Real.log (1+H/L))+1 ∧
      ∀ (t : ℝ) (k : ℕ), 0≤t →
        (k:ℝ)*Real.log 2≤D*Real.log (1+C*t/L) →
        min 1 (Real.log 2/D)*(L+((k-k₀:ℕ):ℝ))≤L+Real.log (1+t/H) := by
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0≤Real.log (1+C*H/L) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  let x : ℝ := (D/Real.log 2)*Real.log (1+C*H/L)
  let k₀ : ℕ := ⌈x⌉₊
  have hx : 0≤x := mul_nonneg (div_nonneg hD.le hlog2.le) hA
  have hceil : x≤(k₀:ℝ) := Nat.le_ceil x
  have hceilup : (k₀:ℝ)<x+1 := Nat.ceil_lt_add_one hx
  have hxscale : x*(Real.log 2/D)=Real.log (1+C*H/L) := by
    dsimp only [x]
    field_simp
  have hthreshold : Real.log (1+C*H/L)≤(k₀:ℝ)*(Real.log 2/D) := by
    rw [← hxscale]
    exact mul_le_mul_of_nonneg_right hceil (by positivity)
  have hfactor : 1+C*H/L≤max 1 C*(1+H/L) := by
    have h1 : (1:ℝ)≤max 1 C := le_max_left _ _
    have h2 : C≤max 1 C := le_max_right _ _
    have h3 := mul_le_mul_of_nonneg_right h2 (div_nonneg hH.le hL.le)
    calc
      1+C*H/L = 1+C*(H/L) := by ring
      _ ≤ max 1 C+max 1 C*(H/L) := add_le_add h1 h3
      _ = max 1 C*(1+H/L) := by ring
  have hlog := Real.log_le_log (by positivity : 0<1+C*H/L) hfactor
  rw [Real.log_mul (by positivity : max 1 C≠0) (by positivity : 1+H/L≠0)] at hlog
  have he : matrixmaxLayerCutoff D C H L=k₀ := rfl
  rw [he]
  refine ⟨?_,?_⟩
  · have hscale := mul_le_mul_of_nonneg_left hlog (div_nonneg hD.le hlog2.le)
    dsimp only [x] at hceilup
    linarith
  · intro t k ht hk
    have htime : 0≤Real.log (1+t/H) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have ha1 : min 1 (Real.log 2/D)≤1 := min_le_left _ _
    have ha2 : min 1 (Real.log 2/D)≤Real.log 2/D := min_le_right _ _
    have hLscale := mul_le_mul_of_nonneg_right ha1 hL.le
    by_cases hkk : k₀≤k
    · have hclock := matrixmax_layer_log_clock D C H L t (k:ℝ) hD hC hH hL ht hk
      have hcast : ((k-k₀:ℕ):ℝ)=(k:ℝ)-(k₀:ℝ) := Nat.cast_sub hkk
      have hdif : (Real.log 2/D)*((k-k₀:ℕ):ℝ)≤Real.log (1+t/H) := by
        rw [hcast]
        have he : (k:ℝ)*Real.log 2/D=(k:ℝ)*(Real.log 2/D) := by ring
        rw [he] at hclock
        nlinarith
      have hdiffscale := mul_le_mul_of_nonneg_right ha2 (Nat.cast_nonneg (k-k₀))
      nlinarith
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hkk)),Nat.cast_zero,add_zero]
      nlinarith


theorem matrixmax_random_cutoff_measurable {Ω : Type*} [MeasurableSpace Ω]
    (D C : ℝ) (H L : Ω → ℝ) (hH : Measurable H) (hL : Measurable L) :
    Measurable (fun ω => matrixmaxLayerCutoff D C (H ω) (L ω)) := by
  unfold matrixmaxLayerCutoff
  exact (measurable_const.mul ((measurable_const.add ((measurable_const.mul hH).div hL)).log)).nat_ceil

end GramCov

set_option autoImplicit false
namespace GramCov
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology ProbabilityTheory ENNReal

theorem matrixmax_conditional_initial_weight_union {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (E : ℕ → Set Ω) (hE : ∀ j,MeasurableSet (E j))
    (a : ℕ → Ω → ℝ) (ha : ∀ j,Measurable[m] (a j)) (ha0 : ∀ j ω,0≤a j ω)
    (B : Ω → ℝ) (hBm : Measurable[m] B) (hB0 : ∀ ω,0≤B ω)
    (hbound : ∀ j,μ[(E j).indicator (fun _ => (1:ℝ)) | m]≤ᵐ[μ] a j)
    (hprefix : ∀ N ω,(∑ j ∈ Finset.range N,a j ω)≤B ω) :
    μ[(⋃ j,E j).indicator (fun _ => (1:ℝ)) | m]≤ᵐ[μ] B := by
  have hU : MeasurableSet (⋃ j,E j) := MeasurableSet.iUnion hE
  have haB (j : ℕ) (ω : Ω) : a j ω≤B ω :=
    (Finset.single_le_sum (fun i (_ : i∈Finset.range (j+1)) => ha0 i ω)
      (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans (hprefix (j+1) ω)
  have hlocal (n : ℕ) : ∀ᵐ ω ∂μ,B ω≤(n:ℝ) →
      (μ[(⋃ j,E j).indicator (fun _ => (1:ℝ)) | m]) ω≤B ω := by
    let S : Set Ω := {ω | B ω≤(n:ℝ)}
    have hS : MeasurableSet[m] S := measurableSet_le hBm measurable_const
    have hS0 : MeasurableSet S := hm _ hS
    have hBi : Integrable B (μ.restrict S) := by
      apply (integrable_const (n:ℝ)).mono' ((hBm.mono hm le_rfl).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem hS0] with ω hω
      rw [Real.norm_eq_abs,abs_of_nonneg (hB0 ω)]
      exact hω
    have hai (j : ℕ) : Integrable (a j) (μ.restrict S) := by
      apply (integrable_const (n:ℝ)).mono' (((ha j).mono hm le_rfl).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem hS0] with ω hω
      rw [Real.norm_eq_abs,abs_of_nonneg (ha0 j ω)]
      exact (haB j ω).trans hω
    have hbounds (j : ℕ) : (μ.restrict S)[(E j).indicator (fun _ => (1:ℝ)) | m]≤ᵐ[μ.restrict S] a j := by
      have he := condExp_restrict_ae_eq_restrict (μ := μ) hm hS ((integrable_const (1:ℝ)).indicator (hE j))
      exact he.trans_le (ae_restrict_of_ae (hbound j))
    have hu := Paper002.Moment.conditional_union_bound m (μ.restrict S) hm E hE a B hai hBi
      hBm.stronglyMeasurable hbounds hprefix
    have he := condExp_restrict_ae_eq_restrict (μ := μ) hm hS ((integrable_const (1:ℝ)).indicator hU)
    have horig : ∀ᵐ ω ∂μ.restrict S,(μ[(⋃ j,E j).indicator (fun _ => (1:ℝ)) | m]) ω≤B ω := by
      filter_upwards [he,hu] with ω he hu
      exact he.symm.le.trans hu
    exact (ae_restrict_iff' hS0).mp horig
  filter_upwards [ae_all_iff.mpr hlocal] with ω hω
  obtain ⟨n,hn⟩ := exists_nat_gt (B ω)
  exact hω n hn.le

theorem matrixmax_conditional_random_power_union {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (E : ℕ → Set Ω) (hE : ∀ j,MeasurableSet (E j))
    (L : Ω → ℝ) (hLm : Measurable[m] L) (hL : ∀ ω,1≤L ω)
    (k₀ : Ω → ℕ) (hk₀ : Measurable[m] k₀) (q C : ℝ) (hq : 1<q) (hC : 0≤C)
    (hbound : ∀ j,μ[(E j).indicator (fun _ => (1:ℝ)) | m]≤ᵐ[μ]
      fun ω => C*(L ω+((j-k₀ ω:ℕ):ℝ))^(-q)) :
    μ[(⋃ j,E j).indicator (fun _ => (1:ℝ)) | m]≤ᵐ[μ]
      fun ω => C*((k₀ ω:ℝ)*(L ω)^(-q)+(1+1/(q-1))*(L ω)^(1-q)) := by
  have hcast : Measurable[m] (fun ω => (k₀ ω:ℝ)) := measurable_from_nat.comp hk₀
  have hdiff (j : ℕ) : Measurable[m] (fun ω => ((j-k₀ ω:ℕ):ℝ)) := by
    have hf : Measurable (fun n : ℕ => ((j-n:ℕ):ℝ)) := measurable_from_nat
    exact hf.comp hk₀
  have ha (j : ℕ) : Measurable[m] (fun ω => C*(L ω+((j-k₀ ω:ℕ):ℝ))^(-q)) :=
    measurable_const.mul ((hLm.add (hdiff j)).pow_const (-q))
  have ha0 (j : ℕ) (ω : Ω) : 0≤C*(L ω+((j-k₀ ω:ℕ):ℝ))^(-q) := by
    have hLp : 0<L ω := lt_of_lt_of_le zero_lt_one (hL ω)
    positivity
  have hBm : Measurable[m] (fun ω => C*((k₀ ω:ℝ)*(L ω)^(-q)+(1+1/(q-1))*(L ω)^(1-q))) :=
    measurable_const.mul ((hcast.mul (hLm.pow_const (-q))).add
      (measurable_const.mul (hLm.pow_const (1-q))))
  have hB0 (ω : Ω) : 0≤C*((k₀ ω:ℝ)*(L ω)^(-q)+(1+1/(q-1))*(L ω)^(1-q)) := by
    have hLp : 0<L ω := lt_of_lt_of_le zero_lt_one (hL ω)
    have hq1 : 0<q-1 := by linarith
    positivity
  have hprefix (N : ℕ) (ω : Ω) :
      (∑ j ∈ Finset.range N,C*(L ω+((j-k₀ ω:ℕ):ℝ))^(-q))≤
        C*((k₀ ω:ℝ)*(L ω)^(-q)+(1+1/(q-1))*(L ω)^(1-q)) := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hC
    have hLp : 0<L ω := lt_of_lt_of_le zero_lt_one (hL ω)
    have hs := (matrixmax_offset_power_tsum (L ω) q (lt_of_lt_of_le zero_lt_one (hL ω)) hq (k₀ ω)).1
    exact (hs.sum_le_tsum (Finset.range N) (fun j _ => Real.rpow_nonneg (by positivity) _)).trans
      (matrixmax_offset_power_rate (L ω) q (hL ω) hq (k₀ ω))
  exact matrixmax_conditional_initial_weight_union m μ hm E hE _ ha ha0 _ hBm hB0 hbound hprefix

theorem matrixmax_conditional_random_increasing_union {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (E : ℕ → Set Ω) (hE : ∀ n,MeasurableSet (E n)) (hmono : Monotone E)
    (B : Ω → ℝ) (hBm : Measurable[m] B) (hB : ∀ ω,0≤B ω)
    (hbound : ∀ n,μ[(E n).indicator (fun _ => (1:ℝ)) | m]≤ᵐ[μ] B) :
    μ[(⋃ n,E n).indicator (fun _ => (1:ℝ)) | m]≤ᵐ[μ] B := by
  classical
  let X : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal ((E n).indicator (fun _ => (1:ℝ)) ω)
  have hX (n : ℕ) : Measurable (X n) := (measurable_const.indicator (hE n)).ennreal_ofReal
  have hXM : Monotone X := by
    intro n k hnk ω
    apply ENNReal.ofReal_le_ofReal
    by_cases hω : ω∈E n
    · rw [Set.indicator_of_mem hω,Set.indicator_of_mem (hmono hnk hω)]
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hxb (n : ℕ) : Paper002.positiveConditionalMoment m μ (X n)≤ᵐ[μ] fun ω => ENNReal.ofReal (B ω) := by
    have he := Paper002.Moment.positive_conditional_ofReal (μ := μ) m hm ((E n).indicator (fun _ => (1:ℝ)))
      (measurable_const.indicator (hE n)) (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
      ((integrable_const (1:ℝ)).indicator (hE n))
    filter_upwards [he,hbound n] with ω he hb
    exact he.le.trans (ENNReal.ofReal_le_ofReal hb)
  have hb := GramCov.LinearMartingale.positive_moment_iSup_bound m μ hm X hX hXM (fun ω => ENNReal.ofReal (B ω)) hBm.ennreal_ofReal hxb
  have heq : (fun ω => ⨆ n : ℕ,X n ω)=fun ω => ENNReal.ofReal ((⋃ n,E n).indicator (fun _ => (1:ℝ)) ω) := by
    funext ω
    by_cases hu : ω∈⋃ n,E n
    · rw [Set.indicator_of_mem hu,ENNReal.ofReal_one]
      apply le_antisymm
      · apply iSup_le
        intro n
        by_cases hω : ω∈E n <;> simp [X,hω]
      · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hu
        exact le_iSup_of_le n (by simp [X,hn])
    · have hall (n : ℕ) : ω∉E n := fun h => hu (Set.mem_iUnion.mpr ⟨n,h⟩)
      simp [X,hall,hu]
  rw [heq] at hb
  exact Paper002.Moment.positive_moment_real_bound (μ := μ) m hm ((⋃ n,E n).indicator (fun _ => (1:ℝ)))
    (B) (measurable_const.indicator (MeasurableSet.iUnion hE))
    (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    ((integrable_const (1:ℝ)).indicator (MeasurableSet.iUnion hE)) hB hb

end GramCov

namespace GramCov
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology ENNReal

theorem matrixmax_actual_random_layer_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (d : ℕ) (hd : 0<d) (F : Filtration ℕ mΩ)
    (L H : Ω → ℝ) (hLm : Measurable[F 0] L) (hHm : Measurable[F 0] H)
    (hL : ∀ ω,1≤L ω) (hH : ∀ ω,L ω≤H ω)
    (C cS cB s Cs ε : ℝ) (hC : 0≤C) (hcS : 0<cS) (hcB : 0<cB)
    (hs : 2<s) (hCs : 0≤Cs) (hε : 0<ε)
    (B : ℕ → Ω → Mat d) (hBm : ∀ t,Measurable[F 0] (B t))
    (hB : ∀ t ω,(B t ω).PosDef) (hmono : ∀ ω,Monotone (fun t => B t ω))
    (hLbound : ∀ ω,(L ω) • (1:Mat d)≤B 0 ω)
    (hupper : ∀ t ω,B t ω≤B 0 ω+(C*(t:ℝ)) • (1:Mat d))
    (hlower : ∀ (t : ℕ) ω,(cB*(L ω+Real.log (1+(t:ℝ)/H ω))) • (1:Mat d)≤B t ω)
    (I : ℕ → Ω → Mat d) (hIm : ∀ t,Measurable (I t))
    (G : Set Ω) (hG : MeasurableSet G) (S : Ω → WithTop ℕ)
    (hS : ∀ (n : ℕ),MeasurableSet {ω | (n:WithTop ℕ)≤S ω})
    (hBI : ∀ (t : ℕ) ω,(t:WithTop ℕ)≤S ω → ω∈G → cS • B t ω≤I t ω)
    (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
    (hRet : ∀ j,Measurable[F j] (Paper002.Moment.FirStoppedScore.retained S v j))
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1))) (K : ℝ) (hK : 0≤K)
    (hbudget : ∀ t ω,(∑ j ∈ Finset.range t,
      vecMulVec (Paper002.Moment.FirStoppedScore.retained S v j ω)
        (Paper002.Moment.FirStoppedScore.retained S v j ω))≤K • B t ω)
    (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
    (hhigh : ∀ j,Paper002.positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cs)
    (T k : ℕ) :
    μ[({ω | ∃ t : ℕ,t≤T ∧ (t:WithTop ℕ)≤S ω ∧
      (2:ℝ)^k≤matrixmaxDetRatio B t ω ∧ matrixmaxDetRatio B t ω<(2:ℝ)^(k+1) ∧
      ω∈G ∧ ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ Paper002.Moment.predictableSum v w t ω)‖}).indicator
      (fun _ => (1:ℝ)) | F 0]≤ᵐ[μ]
      fun ω => (Paper002.Moment.vectorConstant d s (1+Cs) Cs*(d:ℝ)^(s/2))*(2*K)^(s/2)/
        (ε*cS*Real.sqrt (cB*min 1 (Real.log 2/(d:ℝ))*(L ω+((k-matrixmaxLayerCutoff (d:ℝ) C (H ω) (L ω):ℕ):ℝ))))^s := by
  classical
  have hLp (ω : Ω) : 0<L ω := lt_of_lt_of_le zero_lt_one (hL ω)
  have hHp (ω : Ω) : 0<H ω := (hLp ω).trans_le (hH ω)
  have hdp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  let k₀ : Ω → ℕ := fun ω => matrixmaxLayerCutoff (d:ℝ) C (H ω) (L ω)
  have hk₀ : Measurable[F 0] k₀ := @matrixmax_random_cutoff_measurable Ω (F 0) (d:ℝ) C H L hHm hLm
  let a : ℝ := min 1 (Real.log 2/(d:ℝ))
  have ha : 0<a := lt_min zero_lt_one (div_pos (Real.log_pos (by norm_num)) hdp)
  let ell : Ω → ℝ := fun ω => cB*a*(L ω+((k-k₀ ω:ℕ):ℝ))
  have hdiff : Measurable[F 0] (fun ω => ((k-k₀ ω:ℕ):ℝ)) := by
    have hf : Measurable (fun n : ℕ => ((k-n:ℕ):ℝ)) := measurable_from_nat
    exact hf.comp hk₀
  have hellm : Measurable[F 0] ell := measurable_const.mul (hLm.add hdiff)
  have hell (ω : Ω) : 0<ell ω := by dsimp only [ell];have := hLp ω;positivity
  let δ : Ω → ℝ := fun ω => ε*cS*Real.sqrt (ell ω)
  have hδm : Measurable[F 0] δ := measurable_const.mul hellm.sqrt
  have hδ (ω : Ω) : 0<δ ω := mul_pos (mul_pos hε hcS) (Real.sqrt_pos.2 (hell ω))
  let β := matrixmaxDetRatio B
  let start : Ω → ℕ := matrixmaxLayerStart β T k
  let finish : Ω → ℕ := matrixmaxLayerEnd β T k
  have hβ : ∀ t,Measurable[F 0] (β t) := @matrixmax_det_ratio_measurable Ω (F 0) d B hBm
  have htimes := @matrixmax_layer_times_measurable Ω (F 0) β hβ T k
  let A : Ω → Mat d := fun ω => B (start ω) ω
  have hAm : Measurable[F 0] A := Paper002.Moment.measurable_natural_selection (mΩ := F 0) B hBm start htimes.1
  have hA (ω : Ω) : (A ω).PosDef := hB (start ω) ω
  let r := Paper002.Moment.FirStoppedScore.retained S v
  have hbud (ω : Ω) : (∑ j ∈ Finset.range (finish ω),vecMulVec (r j ω) (r j ω))≤(2*K) • A ω :=
    matrixmax_layer_gram_budget B hB hmono r K hK hbudget T k ω
  have htail := matrixmax_actual_whitened_random_tail μ F A hAm hA r hRet w hw finish htimes.2
    (2*K) s Cs (by positivity) hs hCs δ hδm hδ hbud hmean hhigh
  let N := Paper002.Moment.predictableSum v w
  have hNm (t : ℕ) : Measurable (N t) := by
    have h := Finset.measurable_sum (Finset.range t) (fun j _ =>
      ((hw j).mono (F.le (j+1)) le_rfl).smul ((hv j).mono (F.le j) le_rfl))
    simpa only [N,Paper002.Moment.predictableSum,Finset.sum_apply] using h
  have hnorm (t : ℕ) := Paper002.Moment.euclidean_norm_measurable _
    (Paper002.measurable_matrix_mulVec d (fun ω => (I t ω)⁻¹) (N t)
      ((Paper002.measurable_matrix_inverse d).comp (hIm t)) (hNm t))
  let E : Set Ω := {ω | ∃ t : ℕ,t≤T ∧ (t:WithTop ℕ)≤S ω ∧
    (2:ℝ)^k≤β t ω ∧ β t ω<(2:ℝ)^(k+1) ∧ ω∈G ∧ ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ N t ω)‖}
  have hE : MeasurableSet E := by
    simp only [E,Set.setOf_exists,Set.setOf_and]
    exact MeasurableSet.iUnion (fun t => (MeasurableSet.const (t≤T)).inter ((hS t).inter
      ((measurableSet_le measurable_const ((hβ t).mono (F.le 0) le_rfl)).inter
        ((measurableSet_lt ((hβ t).mono (F.le 0) le_rfl) measurable_const).inter
          (hG.inter (measurableSet_le measurable_const (hnorm t)))))))
  let W : Set Ω := {ω | ∃ t : ℕ,t≤finish ω ∧ δ ω≤‖WithLp.toLp 2
    (Paper002.Moment.inverseSqrt (A ω) *ᵥ Paper002.Moment.predictableSum r w t ω)‖}
  have hNr (t : ℕ) : Measurable (Paper002.Moment.predictableSum r w t) := by
    have h := Finset.measurable_sum (Finset.range t) (fun j _ =>
      ((hw j).mono (F.le (j+1)) le_rfl).smul ((hRet j).mono (F.le j) le_rfl))
    simpa only [Paper002.Moment.predictableSum,Finset.sum_apply] using h
  have hAinv := Paper002.Moment.inverse_sqrt_measurable (mΩ := F 0) A hAm hA
  have hW : MeasurableSet W := by
    simp only [W,Set.setOf_exists,Set.setOf_and]
    exact MeasurableSet.iUnion (fun t =>
      (measurableSet_le measurable_const (htimes.2.mono (F.le 0) le_rfl)).inter
        (measurableSet_le (hδm.mono (F.le 0) le_rfl)
          (Paper002.Moment.euclidean_norm_measurable _ (Paper002.measurable_matrix_mulVec d _ _
            (hAinv.mono (F.le 0) le_rfl) (hNr t)))))
  have hsub : E⊆W := by
    rintro ω ⟨t,ht,hSt,hlo,hhi,hGt,hnorm⟩
    have hwindow := matrixmax_layer_window β T k t ω ht hlo hhi
    have hAB : A ω≤B t ω := hmono ω hwindow.1
    have hgrowth := matrixmax_det_growth_bound (B 0 ω) (B t ω) (hB 0 ω) (hB t ω)
      (hmono ω (Nat.zero_le t)) (L ω) C (t:ℝ) (hLp ω) hC (Nat.cast_nonneg t) (hLbound ω) (hupper t ω)
    have hp : (2:ℝ)^k≤(1+C*(t:ℝ)/L ω)^d := hlo.trans hgrowth
    have hlevel : (k:ℝ)*Real.log 2≤(d:ℝ)*Real.log (1+C*(t:ℝ)/L ω) := by
      simpa only [Real.log_pow] using Real.log_le_log (by positivity : 0<(2:ℝ)^k) hp
    have hclock := (matrixmax_layer_cutoff_explicit (d:ℝ) C (H ω) (L ω) hdp hC (hHp ω) (hLp ω)).2
      (t:ℝ) k (Nat.cast_nonneg t) hlevel
    have hscale : ell ω≤cB*(L ω+Real.log (1+(t:ℝ)/H ω)) := by
      dsimp only [ell,a,k₀]
      nlinarith [mul_le_mul_of_nonneg_left hclock hcB.le]
    have hBell : (ell ω) • (1:Mat d)≤B t ω := by
      apply le_trans _ (hlower t ω)
      apply Matrix.le_iff.mpr
      have hp := (Matrix.PosSemidef.one : (1:Mat d).PosSemidef).smul (sub_nonneg.mpr hscale)
      simpa only [sub_smul] using hp
    have hI := matrixmax_posdef_of_lower (B t ω) (I t ω) (hB t ω) cS hcS (hBI t ω hSt hGt)
    have h := matrixmax_inverse_norm_transfer (A ω) (B t ω) (I t ω) (hA ω) (hB t ω) hI
      (N t ω) cS (ell ω) ε hcS (hell ω) hε.le hAB (hBI t ω hSt hGt) hBell hnorm
    refine ⟨t,hwindow.2.1,?_⟩
    rw [show Paper002.Moment.predictableSum r w t ω=N t ω from
      Paper002.Moment.FirStoppedScore.retained_score_before S v w t ω hSt]
    exact h
  have hind : E.indicator (fun _ => (1:ℝ))≤W.indicator (fun _ => (1:ℝ)) := by
    intro ω
    by_cases hω : ω∈E
    · rw [Set.indicator_of_mem hω,Set.indicator_of_mem (hsub hω)]
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  exact (condExp_mono (μ := μ) (m := F 0) ((integrable_const (1:ℝ)).indicator hE)
    ((integrable_const (1:ℝ)).indicator hW) (ae_of_all μ hind)).trans htail

end GramCov

namespace GramCov
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology ENNReal

theorem source_matrixmax_random_constants (d : ℕ) (hd : 0<d) (C cS cB s Cs ε : ℝ)
    (hC : 0≤C) (hcS : 0<cS) (hcB : 0<cB) (hs : 2<s) (hCs : 0≤Cs) (hε : 0<ε) :
    ∃ Q : ℝ,0<Q ∧ ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
        (F : Filtration ℕ mΩ) (L H : Ω → ℝ)
        (hLm : Measurable[F 0] L) (hHm : Measurable[F 0] H)
        (hL : ∀ ω,1≤L ω) (hH : ∀ ω,L ω≤H ω) (B : ℕ → Ω → Mat d)
        (hBm : ∀ t,Measurable[F 0] (B t)) (hmono : ∀ ω,Monotone (fun t => B t ω))
        (hLbound : ∀ ω,(L ω) • (1:Mat d)≤B 0 ω)
        (hupper : ∀ t ω,B t ω≤B 0 ω+(C*(t:ℝ)) • (1:Mat d))
        (hlower : ∀ (t : ℕ) ω,(cB*(L ω+Real.log (1+(t:ℝ)/H ω))) • (1:Mat d)≤B t ω)
        (I : ℕ → Ω → Mat d) (hIm : ∀ t,Measurable (I t))
        (G : Set Ω) (hG : MeasurableSet G) (S : Ω → WithTop ℕ)
        (hS : ∀ (n : ℕ),MeasurableSet {ω | (n:WithTop ℕ)≤S ω})
        (hBI : ∀ (t : ℕ) ω,(t:WithTop ℕ)≤S ω → ω∈G → cS • B t ω≤I t ω)
        (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
        (hRet : ∀ j,Measurable[F j] (Paper002.Moment.FirStoppedScore.retained S v j))
        (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1))) (K : ℝ) (hK : 0≤K)
        (hbudget : ∀ t ω,(∑ j ∈ Finset.range t,
          vecMulVec (Paper002.Moment.FirStoppedScore.retained S v j ω)
            (Paper002.Moment.FirStoppedScore.retained S v j ω))≤K • B t ω)
        (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
        (hhigh : ∀ j,Paper002.positiveConditionalMoment (F j) μ
          (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cs),
        μ[({ω | ∃ t : ℕ,(t:WithTop ℕ)≤S ω ∧ ω∈G ∧
          ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ Paper002.Moment.predictableSum v w t ω)‖}).indicator
          (fun _ => (1:ℝ)) | F 0]≤ᵐ[μ]
          fun ω => Q*K^(s/2)*((L ω)^(1-s/2)+(1+Real.log (1+H ω/L ω))*(L ω)^(-(s/2))) := by
  classical
  let q : ℝ := s/2
  let a : ℝ := min 1 (Real.log 2/(d:ℝ))
  let V : ℝ := Paper002.Moment.vectorConstant d s (1+Cs) Cs*(d:ℝ)^q
  let A₀ : ℝ := ((d:ℝ)/Real.log 2)*(Real.log (max 1 C)+1)+1
  let D₀ : ℝ := 1+1/(q-1)
  let Z : ℝ := V*2^q/((ε*cS)^s*(cB*a)^q)
  let Q : ℝ := Z*(A₀+D₀)
  have hq : 1<q := by dsimp only [q];linarith
  have hdp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0<a := lt_min zero_lt_one (div_pos hlog2 hdp)
  have hV : 0<V := by
    have hm := Paper002.Moment.maximal_constant_pos hs (show 0≤1+Cs by positivity) hCs
    dsimp only [V,Paper002.Moment.vectorConstant]
    positivity
  have hA₀ : 0<A₀ := by
    have hl := Real.log_nonneg (le_max_left (1:ℝ) C)
    dsimp only [A₀]
    positivity
  have hD₀ : 0<D₀ := by
    have hq1 : 0<q-1 := by linarith
    dsimp only [D₀]
    positivity
  have hZ : 0<Z := by dsimp only [Z];positivity
  have hQ : 0<Q := mul_pos hZ (add_pos hA₀ hD₀)
  refine ⟨Q,hQ,?_⟩
  intro Ω mΩ μ inst F L H hLm hHm hL hH B hBm hmono hLbound hupper hlower I hIm G hG S hS hBI v hv hRet w hw K hK hbudget hmean hhigh
  have hLp (ω : Ω) : 0<L ω := lt_of_lt_of_le zero_lt_one (hL ω)
  have hHp (ω : Ω) : 0<H ω := (hLp ω).trans_le (hH ω)
  have hB (t : ℕ) (ω : Ω) : (B t ω).PosDef :=
    matrixmax_posdef_of_lower (1:Mat d) (B t ω) Matrix.PosDef.one (L ω) (hLp ω)
      ((hLbound ω).trans (hmono ω (Nat.zero_le t)))
  let k₀ : Ω → ℕ := fun ω => matrixmaxLayerCutoff (d:ℝ) C (H ω) (L ω)
  have hk₀m : Measurable[F 0] k₀ := @matrixmax_random_cutoff_measurable Ω (F 0) (d:ℝ) C H L hHm hLm
  have hk₀ (ω : Ω) : (k₀ ω:ℝ)≤((d:ℝ)/Real.log 2)*(Real.log (max 1 C)+Real.log (1+H ω/L ω))+1 :=
    (matrixmax_layer_cutoff_explicit (d:ℝ) C (H ω) (L ω) hdp hC (hHp ω) (hLp ω)).1
  let β := matrixmaxDetRatio B
  have hβ (t : ℕ) : Measurable (β t) :=
    (matrixmax_det_ratio_measurable B (fun t => (hBm t).mono (F.le 0) le_rfl) t)
  let N := Paper002.Moment.predictableSum v w
  have hNm (t : ℕ) : Measurable (N t) := by
    have h := Finset.measurable_sum (Finset.range t) (fun j _ =>
      ((hw j).mono (F.le (j+1)) le_rfl).smul ((hv j).mono (F.le j) le_rfl))
    simpa only [N,Paper002.Moment.predictableSum,Finset.sum_apply] using h
  have hnorm (t : ℕ) := Paper002.Moment.euclidean_norm_measurable _
    (Paper002.measurable_matrix_mulVec d (fun ω => (I t ω)⁻¹) (N t)
      ((Paper002.measurable_matrix_inverse d).comp (hIm t)) (hNm t))
  let E : ℕ → ℕ → Set Ω := fun T k => {ω | ∃ t : ℕ,t≤T ∧ (t:WithTop ℕ)≤S ω ∧
    (2:ℝ)^k≤β t ω ∧ β t ω<(2:ℝ)^(k+1) ∧ ω∈G ∧ ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ N t ω)‖}
  let U : ℕ → Set Ω := fun T => {ω | ∃ t : ℕ,t≤T ∧ (t:WithTop ℕ)≤S ω ∧ ω∈G ∧
    ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ N t ω)‖}
  have hE (T k : ℕ) : MeasurableSet (E T k) := by
    simp only [E,Set.setOf_exists,Set.setOf_and]
    exact MeasurableSet.iUnion (fun t => (MeasurableSet.const (t≤T)).inter ((hS t).inter
      ((measurableSet_le measurable_const (hβ t)).inter
        ((measurableSet_lt (hβ t) measurable_const).inter (hG.inter (measurableSet_le measurable_const (hnorm t)))))))
  have hU (T : ℕ) : MeasurableSet (U T) := by
    simp only [U,Set.setOf_exists,Set.setOf_and]
    exact MeasurableSet.iUnion (fun t => (MeasurableSet.const (t≤T)).inter
      ((hS t).inter (hG.inter (measurableSet_le measurable_const (hnorm t)))))
  have hbound (T k : ℕ) : μ[(E T k).indicator (fun _ => (1:ℝ)) | F 0]≤ᵐ[μ]
      fun ω => (Z*K^q)*(L ω+((k-k₀ ω:ℕ):ℝ))^(-q) := by
    have h := matrixmax_actual_random_layer_tail μ d hd F L H hLm hHm hL hH C cS cB s Cs ε hC hcS hcB hs hCs hε
      B hBm hB hmono hLbound hupper hlower I hIm G hG S hS hBI v hv hRet w hw K hK hbudget hmean hhigh T k
    filter_upwards [h] with ω hω
    apply hω.trans_eq
    exact matrixmax_layer_probability_factor V K s ε cS cB a (L ω+((k-k₀ ω:ℕ):ℝ))
      hK hε hcS hcB ha (by have := hLp ω;positivity)
  have hEq (T : ℕ) : U T=⋃ k,E T k := by
    ext ω
    constructor
    · rintro ⟨t,ht,hSt,hGt,hnorm⟩
      have hβ1 : 1≤β t ω := by
        have hm := matrixmax_det_ratio_mono B hB hmono ω (Nat.zero_le t)
        change β 0 ω≤β t ω at hm
        have hz : β 0 ω=1 := matrixmax_det_ratio_initial B hB ω
        rw [hz] at hm
        exact hm
      obtain ⟨k,hlo,hhi⟩ := exists_nat_pow_near hβ1 (by norm_num : (1:ℝ)<2)
      exact Set.mem_iUnion.mpr ⟨k,t,ht,hSt,hlo,hhi,hGt,hnorm⟩
    · intro h
      obtain ⟨k,t,ht,hSt,hlo,hhi,hGt,hnorm⟩ := Set.mem_iUnion.mp h
      exact ⟨t,ht,hSt,hGt,hnorm⟩
  have hlogH (ω : Ω) : 0≤Real.log (1+H ω/L ω) := Real.log_nonneg (le_add_of_nonneg_right (by have := hLp ω;have := hHp ω;positivity))
  have hCount (ω : Ω) : (k₀ ω:ℝ)≤A₀*(1+Real.log (1+H ω/L ω)) :=
    matrixmax_layer_count_bound (d:ℝ) C (H ω) (L ω) hdp (hHp ω) (hLp ω) (k₀ ω) (hk₀ ω)
  have hweight (ω : Ω) : (k₀ ω:ℝ)*(L ω)^(-q)+D₀*(L ω)^(1-q)≤
      (A₀+D₀)*((L ω)^(1-q)+(1+Real.log (1+H ω/L ω))*(L ω)^(-q)) := by
    have hh := mul_le_mul_of_nonneg_right (hCount ω) (Real.rpow_nonneg (hLp ω).le (-q))
    have h1 := mul_nonneg hA₀.le (Real.rpow_nonneg (hLp ω).le (1-q))
    have h2 := mul_nonneg hD₀.le (mul_nonneg (by have := hlogH ω;linarith : 0≤1+Real.log (1+H ω/L ω))
      (Real.rpow_nonneg (hLp ω).le (-q)))
    nlinarith
  have hfinite (T : ℕ) : μ[(U T).indicator (fun _ => (1:ℝ)) | F 0]≤ᵐ[μ]
      fun ω => Q*K^q*((L ω)^(1-q)+(1+Real.log (1+H ω/L ω))*(L ω)^(-q)) := by
    have hu := matrixmax_conditional_random_power_union (F 0) μ (F.le 0) (E T) (hE T)
      L hLm hL k₀ hk₀m q (Z*K^q) hq (mul_nonneg hZ.le (Real.rpow_nonneg hK q)) (hbound T)
    rw [← hEq T] at hu
    filter_upwards [hu] with ω hω
    apply hω.trans
    have hh := mul_le_mul_of_nonneg_left (hweight ω) (mul_nonneg hZ.le (Real.rpow_nonneg hK q))
    dsimp only [Q,D₀]
    dsimp only [D₀] at hh
    nlinarith only [hh]
  have hmonoU : Monotone U := by
    intro T R hTR ω
    rintro ⟨t,ht,hSt,hGt,hnorm⟩
    exact ⟨t,ht.trans hTR,hSt,hGt,hnorm⟩
  let R : Ω → ℝ := fun ω => Q*K^q*((L ω)^(1-q)+(1+Real.log (1+H ω/L ω))*(L ω)^(-q))
  have hRm : Measurable[F 0] R := measurable_const.mul
    ((hLm.pow_const (1-q)).add ((measurable_const.add (measurable_const.add (hHm.div hLm)).log).mul
      (hLm.pow_const (-q))))
  have hconst (ω : Ω) : 0≤R ω := by
    dsimp only [R]
    have := hLp ω
    have := hlogH ω
    positivity
  have hfull := matrixmax_conditional_random_increasing_union (F 0) μ (F.le 0) U hU hmonoU R hRm hconst hfinite
  have hfullEq : {ω | ∃ t : ℕ,(t:WithTop ℕ)≤S ω ∧ ω∈G ∧
      ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ N t ω)‖}=⋃ T,U T := by
    ext ω
    constructor
    · rintro ⟨t,hSt,hGt,hnorm⟩
      exact Set.mem_iUnion.mpr ⟨t,t,le_rfl,hSt,hGt,hnorm⟩
    · intro h
      obtain ⟨T,t,ht,hSt,hGt,hnorm⟩ := Set.mem_iUnion.mp h
      exact ⟨t,hSt,hGt,hnorm⟩
  rw [← hfullEq] at hfull
  exact hfull

end GramCov

namespace GramCov
open Real Matrix RLS MeasureTheory ProbabilityTheory Filter Set
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology ENNReal

theorem source_matrixmax_random_all_dimensions (d : ℕ) (C cS cB s Cs ε : ℝ)
    (hC : 0≤C) (hcS : 0<cS) (hcB : 0<cB) (hs : 2<s) (hCs : 0≤Cs) (hε : 0<ε) :
    ∃ Q : ℝ,0<Q ∧ ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
        (F : Filtration ℕ mΩ) (L H : Ω → ℝ)
        (hLm : Measurable[F 0] L) (hHm : Measurable[F 0] H)
        (hL : ∀ ω,1≤L ω) (hH : ∀ ω,L ω≤H ω) (B : ℕ → Ω → Mat d)
        (hBm : ∀ t,Measurable[F 0] (B t)) (hmono : ∀ ω,Monotone (fun t => B t ω))
        (hLbound : ∀ ω,(L ω) • (1:Mat d)≤B 0 ω)
        (hupper : ∀ t ω,B t ω≤B 0 ω+(C*(t:ℝ)) • (1:Mat d))
        (hlower : ∀ (t : ℕ) ω,(cB*(L ω+Real.log (1+(t:ℝ)/H ω))) • (1:Mat d)≤B t ω)
        (I : ℕ → Ω → Mat d) (hIm : ∀ t,Measurable (I t))
        (G : Set Ω) (hG : MeasurableSet G) (S : Ω → WithTop ℕ)
        (hS : ∀ (n : ℕ),MeasurableSet {ω | (n:WithTop ℕ)≤S ω})
        (hBI : ∀ (t : ℕ) ω,(t:WithTop ℕ)≤S ω → ω∈G → cS • B t ω≤I t ω)
        (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
        (hRet : ∀ j,Measurable[F j] (Paper002.Moment.FirStoppedScore.retained S v j))
        (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1))) (K : ℝ) (hK : 0≤K)
        (hbudget : ∀ t ω,(∑ j ∈ Finset.range t,
          vecMulVec (Paper002.Moment.FirStoppedScore.retained S v j ω)
            (Paper002.Moment.FirStoppedScore.retained S v j ω))≤K • B t ω)
        (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
        (hhigh : ∀ j,Paper002.positiveConditionalMoment (F j) μ
          (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cs),
        μ[({ω | ∃ t : ℕ,(t:WithTop ℕ)≤S ω ∧ ω∈G ∧
          ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ Paper002.Moment.predictableSum v w t ω)‖}).indicator
          (fun _ => (1:ℝ)) | F 0]≤ᵐ[μ]
          fun ω => Q*K^(s/2)*((L ω)^(1-s/2)+(1+Real.log (1+H ω/L ω))*(L ω)^(-(s/2)))  := by
  by_cases hd : d=0
  · subst d
    refine ⟨1,zero_lt_one,?_⟩
    intro Ω mΩ μ inst F L H hLm hHm hL hH B hBm hmono hLbound hupper hlower I hIm G hG S hS hBI v hv hRet w hw K hK hbudget hmean hhigh
    have hzero (t : ℕ) (ω : Ω) :
        ‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ Paper002.Moment.predictableSum v w t ω)‖=0 := by
      have hz : (I t ω)⁻¹ *ᵥ Paper002.Moment.predictableSum v w t ω=(0:Vec 0) := Subsingleton.elim _ _
      rw [hz,WithLp.toLp_zero,norm_zero]
    have hEmpty : {ω | ∃ t : ℕ,(t:WithTop ℕ)≤S ω ∧ ω∈G ∧
        ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ Paper002.Moment.predictableSum v w t ω)‖}=∅ := by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      rintro ⟨t,ht,hGt,hnorm⟩
      rw [hzero] at hnorm
      linarith
    rw [hEmpty,Set.indicator_empty]
    change μ[(0 : Ω → ℝ) | F 0]≤ᵐ[μ] _
    rw [condExp_zero]
    exact ae_of_all μ (fun ω => by
      have hLp : 0≤L ω := by have := hL ω;linarith
      have hlogH : 0≤Real.log (1+H ω/L ω) := Real.log_nonneg
        (le_add_of_nonneg_right (div_nonneg (by have := hH ω;have := hL ω;linarith) hLp))
      simp only [Pi.zero_apply]
      positivity)
  · exact source_matrixmax_random_constants d (Nat.pos_of_ne_zero hd) C cS cB s Cs ε hC hcS hcB hs hCs hε

theorem source_matrixmax_random_strict_tail (d : ℕ) (C cS cB s Cs ε : ℝ)
    (hC : 0≤C) (hcS : 0<cS) (hcB : 0<cB) (hs : 2<s) (hCs : 0≤Cs) (hε : 0<ε) :
    ∃ Q : ℝ,0<Q ∧ ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
        (F : Filtration ℕ mΩ) (L H : Ω → ℝ)
        (hLm : Measurable[F 0] L) (hHm : Measurable[F 0] H)
        (hL : ∀ ω,1≤L ω) (hH : ∀ ω,L ω≤H ω) (B : ℕ → Ω → Mat d)
        (hBm : ∀ t,Measurable[F 0] (B t)) (hmono : ∀ ω,Monotone (fun t => B t ω))
        (hLbound : ∀ ω,(L ω) • (1:Mat d)≤B 0 ω)
        (hupper : ∀ t ω,B t ω≤B 0 ω+(C*(t:ℝ)) • (1:Mat d))
        (hlower : ∀ (t : ℕ) ω,(cB*(L ω+Real.log (1+(t:ℝ)/H ω))) • (1:Mat d)≤B t ω)
        (I : ℕ → Ω → Mat d) (hIm : ∀ t,Measurable (I t))
        (G : Set Ω) (hG : MeasurableSet G) (S : Ω → WithTop ℕ)
        (hS : ∀ (n : ℕ),MeasurableSet {ω | (n:WithTop ℕ)≤S ω})
        (hBI : ∀ (t : ℕ) ω,(t:WithTop ℕ)≤S ω → ω∈G → cS • B t ω≤I t ω)
        (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
        (hRet : ∀ j,Measurable[F j] (Paper002.Moment.FirStoppedScore.retained S v j))
        (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1))) (K : ℝ) (hK : 0≤K)
        (hbudget : ∀ t ω,(∑ j ∈ Finset.range t,
          vecMulVec (Paper002.Moment.FirStoppedScore.retained S v j ω)
            (Paper002.Moment.FirStoppedScore.retained S v j ω))≤K • B t ω)
        (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
        (hhigh : ∀ j,Paper002.positiveConditionalMoment (F j) μ
          (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cs),
        μ[({ω | ∃ t : ℕ,(t:WithTop ℕ)≤S ω ∧ ω∈G ∧
          ε<‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ Paper002.Moment.predictableSum v w t ω)‖}).indicator
          (fun _ => (1:ℝ)) | F 0]≤ᵐ[μ]
          fun ω => Q*K^(s/2)*((L ω)^(1-s/2)+(1+Real.log (1+H ω/L ω))*(L ω)^(-(s/2)))  := by
  classical
  obtain ⟨Q,hQ,hbound⟩ := source_matrixmax_random_all_dimensions d C cS cB s Cs ε hC hcS hcB hs hCs hε
  refine ⟨Q,hQ,?_⟩
  intro Ω mΩ μ inst F L H hLm hHm hL hH B hBm hmono hLbound hupper hlower I hIm G hG S hS hBI v hv hRet w hw K hK hbudget hmean hhigh
  have hb := hbound μ F L H hLm hHm hL hH B hBm hmono hLbound hupper hlower I hIm G hG S hS hBI v hv hRet w hw K hK hbudget hmean hhigh
  let N := Paper002.Moment.predictableSum v w
  have hNm (t : ℕ) : Measurable (N t) := by
    have h := Finset.measurable_sum (Finset.range t) (fun j _ =>
      ((hw j).mono (F.le (j+1)) le_rfl).smul ((hv j).mono (F.le j) le_rfl))
    simpa only [N,Paper002.Moment.predictableSum,Finset.sum_apply] using h
  have hnorm (t : ℕ) := Paper002.Moment.euclidean_norm_measurable _
    (Paper002.measurable_matrix_mulVec d (fun ω => (I t ω)⁻¹) (N t)
      ((Paper002.measurable_matrix_inverse d).comp (hIm t)) (hNm t))
  let E : Set Ω := {ω | ∃ t : ℕ,(t:WithTop ℕ)≤S ω ∧ ω∈G ∧
    ε<‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ N t ω)‖}
  let T : Set Ω := {ω | ∃ t : ℕ,(t:WithTop ℕ)≤S ω ∧ ω∈G ∧
    ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ N t ω)‖}
  have hE : MeasurableSet E := by
    simp only [E,Set.setOf_exists,Set.setOf_and]
    exact MeasurableSet.iUnion (fun t => (hS t).inter
      (hG.inter (measurableSet_lt measurable_const (hnorm t))))
  have hT : MeasurableSet T := by
    simp only [T,Set.setOf_exists,Set.setOf_and]
    exact MeasurableSet.iUnion (fun t => (hS t).inter
      (hG.inter (measurableSet_le measurable_const (hnorm t))))
  have hsub : E⊆T := by
    rintro ω ⟨t,ht,hGt,hnorm⟩
    exact ⟨t,ht,hGt,hnorm.le⟩
  have hind : E.indicator (fun _ => (1:ℝ))≤T.indicator (fun _ => (1:ℝ)) := by
    intro ω
    by_cases hω : ω∈E
    · rw [Set.indicator_of_mem hω,Set.indicator_of_mem (hsub hω)]
    · rw [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hmonoCE := condExp_mono (μ := μ) (m := F 0)
    ((integrable_const (1:ℝ)).indicator hE) ((integrable_const (1:ℝ)).indicator hT) (ae_of_all μ hind)
  exact hmonoCE.trans hb

end GramCov
