import Paper.StableScoreMoment
import Paper.MatrixMaxRandom
import Paper.ClockBudget
import Paper.ReferenceScoreMoment

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology BigOperators
namespace GramCov.LocalEnergy

noncomputable def noiseEnvelope {Ω : Type*} (ρ : ℝ) (w : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range t,ρ^(t-(j+1))*|w j ω|

theorem noise_envelope_nonnegative {Ω : Type*} (ρ : ℝ) (hρ : 0≤ρ)
    (w : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : 0≤noiseEnvelope ρ w t ω :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (pow_nonneg hρ _) (abs_nonneg _))

theorem noise_envelope_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (fil : Filtration ℕ mΩ) (ρ : ℝ) (w : ℕ → Ω → ℝ)
    (hw : ∀ j,Measurable[fil (j+1)] (w j)) (t : ℕ) :
    Measurable[fil t] (noiseEnvelope ρ w t) := by
  apply Finset.measurable_sum
  intro j hj
  have hjt : j+1≤t := by simpa only [Finset.mem_range] using hj
  exact measurable_const.mul (continuous_abs.measurable.comp ((hw j).mono (fil.mono hjt) le_rfl))

theorem geometric_envelope_weights (ρ : ℝ) (hρ : 0≤ρ) (hρ1 : ρ<1) (t : ℕ) :
    (∑ j ∈ Finset.range t,|ρ^(t-(j+1))|)≤(1-ρ)⁻¹ := by
  have hg : Summable (fun j : ℕ => |ρ^j|) := by
    simpa only [abs_of_nonneg (pow_nonneg hρ _)] using summable_geometric_of_lt_one hρ hρ1
  have he : (∑' j : ℕ,|ρ^j|)=(1-ρ)⁻¹ := by
    simpa only [abs_of_nonneg (pow_nonneg hρ _)] using tsum_geometric_of_lt_one hρ hρ1
  exact (GramCov.AuxiliaryScore.reversed_impulse_absolute_sum (fun j => ρ^j) hg t).trans_eq he

theorem noise_envelope_power_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    (ρ p K : ℝ) (hρ : 0≤ρ) (hρ1 : ρ<1) (hp : 1≤p) (hK : 0≤K)
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[fil (j+1)] (w j))
    (hhigh : ∀ j,positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (|w j ω|^p))≤ᵐ[μ]
      fun _ => ENNReal.ofReal K) (t : ℕ) :
    positiveConditionalMoment (fil 0) μ (fun ω => ENNReal.ofReal (|noiseEnvelope ρ w t ω|^p))≤ᵐ[μ]
      fun _ => ENNReal.ofReal (K*((1-ρ)⁻¹)^p) := by
  let a : Fin t → Ω → ℝ := fun i _ => ρ^(t-(i.val+1))
  have ha (i : Fin t) : Measurable[fil 0] (a i) := measurable_const
  have hs (ω : Ω) : (∑ i : Fin t,|a i ω|)≤(1-ρ)⁻¹ := by
    dsimp only [a]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => |ρ^(t-(j+1))|) t]
    exact geometric_envelope_weights ρ hρ hρ1 t
  have hnoise (i : Fin t) : positiveConditionalMoment (fil 0) μ
      (fun ω => ENNReal.ofReal (|(|w i.val ω|)|^p))≤ᵐ[μ] fun _ => ENNReal.ofReal K := by
    simpa only [abs_abs] using positive_moment_bound_tower (fil 0) (fil i.val) μ
      (fil.mono (Nat.zero_le _)) (fil.le _) _
      (((continuous_abs.measurable.comp ((hw i.val).mono (fil.le (i.val+1)) le_rfl)).pow_const p).ennreal_ofReal)
      (ENNReal.ofReal K) (hhigh i.val)
  have h := GramCov.AuxiliaryScore.initial_finite_filter_power_bound (fil 0) μ (fil.le 0) t a
    (fun i ω => |w i.val ω|) p ((1-ρ)⁻¹) K hp (inv_nonneg.mpr (sub_nonneg.mpr hρ1.le)) hK ha
    (fun i => continuous_abs.measurable.comp ((hw i.val).mono (fil.le (i.val+1)) le_rfl)) hs hnoise
  have he (ω : Ω) : (∑ i : Fin t,a i ω*|w i.val ω|)=noiseEnvelope ρ w t ω := by
    dsimp only [a,noiseEnvelope]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ρ^(t-(j+1))*|w j ω|) t]
  simp_rw [he] at h
  exact h

theorem shifted_power_prefix_budget (L p : ℝ) (hL : 1≤L) (hp : 1<p) (N : ℕ) :
    (∑ t ∈ Finset.range N,(L+(t : ℝ))^(-p))≤(1+1/(p-1))*L^(1-p) := by
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hp0 : 0<p-1 := by linarith
  have hf : L^(-p)≤L^(1-p) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  cases N with
  | zero => simp;positivity
  | succ N =>
    have h := GramCov.PredictableClock.predictable_clock_power_budget (fun _ => (1 : ℝ))
      (fun _ => zero_le_one) L p hL0 hp N
    have he (j : ℕ) : GramCov.PredictableClock.clock (fun _ => (1 : ℝ)) (j+1)=(j : ℝ)+1 := by
      simp [GramCov.PredictableClock.clock]
    simp_rw [he] at h
    simp only [one_mul] at h
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤L^(1-p)/(p-1)+L^(1-p) := add_le_add h hf
      _ = _ := by ring

theorem shifted_power_series_budget (L p : ℝ) (hL : 1≤L) (hp : 1<p) :
    Summable (fun t : ℕ => (L+(t : ℝ))^(-p)) ∧
      (∑' t : ℕ,(L+(t : ℝ))^(-p))≤(1+1/(p-1))*L^(1-p) := by
  have hnon (t : ℕ) : 0≤(L+(t : ℝ))^(-p) := Real.rpow_nonneg (by positivity) _
  exact ⟨summable_of_sum_range_le hnon (shifted_power_prefix_budget L p hL hp),
    Real.tsum_le_of_sum_range_le hnon (shifted_power_prefix_budget L p hL hp)⟩

theorem normalized_power_series_budget (L q : ℝ) (hL : 1≤L) (hq : 1<q) :
    Summable (fun t : ℕ => (L+(t : ℝ))^(-q)*L^(q-1)) ∧
      (∑' t : ℕ,(L+(t : ℝ))^(-q)*L^(q-1))≤1+1/(q-1) := by
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have h := shifted_power_series_budget L q hL hq
  refine ⟨h.1.mul_right _,?_⟩
  rw [tsum_mul_right]
  have hb := mul_le_mul_of_nonneg_right h.2 (Real.rpow_nonneg hL0.le (q-1))
  have he : L^(1-q)*L^(q-1)=1 := by
    rw [←Real.rpow_add hL0]
    rw [show 1-q+(q-1)=(0 : ℝ) by ring,Real.rpow_zero]
  simpa only [mul_assoc,he,mul_one] using hb

theorem initial_moment_normalized_series {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (f : ℕ → Ω → ℝ) (hf : ∀ t,Measurable (f t))
    (L : Ω → ℝ) (hLm : Measurable[m] L) (hL : ∀ ω,1≤L ω)
    (p q C : ℝ) (hq : 1<q) (hC : 0≤C)
    (hbound : ∀ t,positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|f t ω|^p))≤ᵐ[μ]
      fun _ => ENNReal.ofReal C) :
    positiveConditionalMoment m μ
      (fun ω => ∑' t : ℕ,ENNReal.ofReal (|f t ω|^p*(L ω+(t : ℝ))^(-q)*(L ω)^(q-1)))≤ᵐ[μ]
      fun _ => ENNReal.ofReal (C*(1+1/(q-1))) := by
  let k : ℕ → Ω → ℝ := fun t ω => (L ω+(t : ℝ))^(-q)*(L ω)^(q-1)
  have hk (t : ℕ) : Measurable[m] (k t) :=
    ((hLm.add_const (t : ℝ)).pow_const (-q)).mul (hLm.pow_const (q-1))
  have hk0 (t : ℕ) (ω : Ω) : 0≤k t ω := by
    have hl := hL ω
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  let X : ℕ → Ω → ℝ≥0∞ := fun t ω => ENNReal.ofReal (k t ω)*ENNReal.ofReal (|f t ω|^p)
  have hX (t : ℕ) : Measurable (X t) := ((hk t).mono hm le_rfl).ennreal_ofReal.mul
    ((continuous_abs.measurable.comp (hf t)).pow_const p).ennreal_ofReal
  have hs := positive_moment_tsum m μ hm X hX
  have hpull (t : ℕ) := positive_moment_pullout m μ hm
    (fun ω => ENNReal.ofReal (|f t ω|^p)) (fun ω => ENNReal.ofReal (k t ω))
    ((continuous_abs.measurable.comp (hf t)).pow_const p).ennreal_ofReal (hk t).ennreal_ofReal
  have hall := ae_all_iff.mpr (fun t => (hpull t).and (hbound t))
  have he (ω : Ω) : (∑' t : ℕ,X t ω)=
      ∑' t : ℕ,ENNReal.ofReal (|f t ω|^p*(L ω+(t : ℝ))^(-q)*(L ω)^(q-1)) := by
    apply tsum_congr
    intro t
    rw [show X t ω=ENNReal.ofReal (k t ω)*ENNReal.ofReal (|f t ω|^p) from rfl,
      ←ENNReal.ofReal_mul (hk0 t ω)]
    congr 1
    dsimp only [k]
    ring
  simp_rw [←he] at hs ⊢
  filter_upwards [hs,hall] with ω hs hall
  rw [hs]
  calc
    _ ≤∑' t : ℕ,ENNReal.ofReal (C*k t ω) := ENNReal.tsum_le_tsum (fun t => by
      change positiveConditionalMoment m μ
        (fun ω => ENNReal.ofReal (k t ω)*ENNReal.ofReal (|f t ω|^p)) ω≤_
      rw [(hall t).1]
      apply (mul_le_mul_left' (hall t).2 _).trans_eq
      rw [←ENNReal.ofReal_mul (hk0 t ω),mul_comm])
    _ = ENNReal.ofReal (C*(∑' t : ℕ,k t ω)) := by
      have hkS : Summable (fun t : ℕ => C*k t ω) :=
        ((normalized_power_series_budget (L ω) q (hL ω) hq).1).mul_left C
      rw [←ENNReal.ofReal_tsum_of_nonneg (fun t => mul_nonneg hC (hk0 t ω)) hkS,tsum_mul_left]
    _ ≤_ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (normalized_power_series_budget (L ω) q (hL ω) hq).2 hC)

theorem initial_moment_polynomial_probability {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (f : ℕ → Ω → ℝ) (hf : ∀ t,Measurable (f t))
    (L : Ω → ℝ) (hLm : Measurable[m] L) (hL : ∀ ω,1≤L ω)
    (p γ C A : ℝ) (hp : 0<p) (hq : 1<γ*p/2) (hC : 0≤C) (hA : 0<A)
    (hbound : ∀ t,positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (|f t ω|^p))≤ᵐ[μ]
      fun _ => ENNReal.ofReal C) :
    μ[({ω | ∃ t : ℕ,A*(L ω+(t : ℝ))^γ<(f t ω)^2}).indicator (fun _ => (1 : ℝ))|m]≤ᵐ[μ]
      fun ω => (C*(1+1/(γ*p/2-1)))/(A^(p/2)*(L ω)^(γ*p/2-1)) := by
  classical
  let q := γ*p/2
  let X := fun ω => ∑' t : ℕ,ENNReal.ofReal (|f t ω|^p*(L ω+(t : ℝ))^(-q)*(L ω)^(q-1))
  let a := fun ω => A^(p/2)*(L ω)^(q-1)
  let E : Set Ω := {ω | ∃ t : ℕ,A*(L ω+(t : ℝ))^γ<(f t ω)^2}
  have hLa : Measurable L := hLm.mono hm le_rfl
  have hX : Measurable X := Measurable.ennreal_tsum fun t =>
    (((continuous_abs.measurable.comp (hf t)).pow_const p).mul
      ((hLa.add_const (t : ℝ)).pow_const (-q)) |>.mul (hLa.pow_const (q-1))).ennreal_ofReal
  have ha : Measurable[m] a := measurable_const.mul (hLm.pow_const (q-1))
  have ha0 (ω : Ω) : 0<a ω := mul_pos (Real.rpow_pos_of_pos hA _)
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hL ω)) _)
  have hE : MeasurableSet E := by
    simp only [E,Set.setOf_exists]
    exact MeasurableSet.iUnion fun t => measurableSet_lt
      (measurable_const.mul ((hLa.add_const (t : ℝ)).pow_const γ)) ((hf t).pow_const 2)
  have hseries := initial_moment_normalized_series m μ hm f hf L hLm hL p q C hq hC hbound
  have hq0 : 0<q-1 := by dsimp only [q];linarith
  apply GramCov.matrixmax_conditional_random_threshold m μ hm X hX a ha ha0
    (C*(1+1/(q-1))) (by positivity) hseries E hE
  intro ω hω
  obtain ⟨t,ht⟩ := hω
  have hl : 0<L ω := lt_of_lt_of_le zero_lt_one (hL ω)
  have hb : 0<L ω+(t : ℝ) := add_pos_of_pos_of_nonneg hl (Nat.cast_nonneg t)
  have hpow := Real.rpow_le_rpow (mul_nonneg hA.le (Real.rpow_nonneg hb.le γ)) ht.le
    (by linarith : 0≤p/2)
  rw [GramCov.AuxiliaryScore.square_half_power,Real.mul_rpow hA.le (Real.rpow_nonneg hb.le γ),
    ←Real.rpow_mul hb.le] at hpow
  rw [show γ*(p/2)=q by dsimp only [q];ring] at hpow
  have hk : 0≤(L ω+(t : ℝ))^(-q)*(L ω)^(q-1) :=
    mul_nonneg (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hl.le _)
  have hmul := mul_le_mul_of_nonneg_right hpow hk
  have hcancel : (L ω+(t : ℝ))^q*(L ω+(t : ℝ))^(-q)=1 := by
    rw [←Real.rpow_add hb,add_neg_cancel,Real.rpow_zero]
  have hterm : a ω≤|f t ω|^p*(L ω+(t : ℝ))^(-q)*(L ω)^(q-1) := by
    calc
      _ = A^(p/2)*((L ω+(t : ℝ))^q*(L ω+(t : ℝ))^(-q))*(L ω)^(q-1) := by
        rw [hcancel];simp only [a,mul_one]
      _ ≤_ := by nlinarith only [hmul]
  exact (ENNReal.ofReal_le_ofReal hterm).trans (ENNReal.le_tsum t)

theorem source_noise_envelope_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (fil : Filtration ℕ mΩ)
    (ρ p γ K A : ℝ) (hρ : 0≤ρ) (hρ1 : ρ<1) (hp : 2<p) (hγ : 1<γ*p/2)
    (hK : 0≤K) (hA : 0<A) (b : ℕ)
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[fil (j+1)] (w j))
    (hhigh : ∀ j,positiveConditionalMoment (fil j) μ (fun ω => ENNReal.ofReal (|w j ω|^p))≤ᵐ[μ]
      fun _ => ENNReal.ofReal K)
    (L : Ω → ℝ) (hLm : Measurable[fil 0] L) (hL : ∀ ω,1≤L ω) :
    μ[({ω | ∃ t : ℕ,A*(L ω+(t : ℝ))^γ<(noiseEnvelope ρ w (t+b) ω)^2}).indicator
      (fun _ => (1 : ℝ))|fil 0]≤ᵐ[μ]
      fun ω => (K*((1-ρ)⁻¹)^p*(1+1/(γ*p/2-1)))/(A^(p/2)*(L ω)^(γ*p/2-1)) := by
  exact initial_moment_polynomial_probability (fil 0) μ (fil.le 0)
    (fun t => noiseEnvelope ρ w (t+b))
    (fun t => (noise_envelope_adapted fil ρ w hw (t+b)).mono (fil.le (t+b)) le_rfl)
    L hLm hL p γ (K*((1-ρ)⁻¹)^p) A (by linarith) hγ
    (mul_nonneg hK (Real.rpow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hρ1.le)) _)) hA
    (fun t => noise_envelope_power_moment μ fil ρ p K hρ hρ1 (by linarith) hK w hw hhigh (t+b))

theorem noise_envelope_error_tendsto_zero {ι : Type*} (l : Filter ι) (L : ι → ℝ)
    (hL : Tendsto L l atTop) (p γ C A : ℝ) (hγ : 1<γ*p/2) (hA : 0<A) :
    Tendsto (fun i => (C*(1+1/(γ*p/2-1)))/(A^(p/2)*(L i)^(γ*p/2-1))) l (𝓝 0) := by
  have hpow := (tendsto_rpow_atTop (by linarith : 0<γ*p/2-1)).comp hL
  exact tendsto_const_nhds.div_atTop
    (Tendsto.const_mul_atTop' (Real.rpow_pos_of_pos hA (p/2)) hpow)

end GramCov.LocalEnergy
