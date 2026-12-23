import TAC.Delayed
import Mathlib.Probability.Kernel.CondDistrib
open MeasureTheory Matrix GramCov GramCov.SourceWeak GramCov.LiteratureMatrixStopping
open scoped ProbabilityTheory MatrixOrder BigOperators GramCov Matrix.Norms.Operator
namespace TAC.Delayed
open GramCov.RLS Real ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1200000
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

-- main.tex 694–699. Split at B times the mean, then at 4B times the mean denominator.
theorem clipped_integral (ν : Measure Ω) (Y T Z : Ω → ℝ)
    (p K B : ℝ) (hp : 1 < p) (hb : 0 < B) (hk : 4*K ≤ B^(p-1))
    (hy : ∀ᵐ x ∂ν, 0 ≤ Y x ∧ 0 < T x ∧ Z x = (T x)⁻¹*Y x)
    (hi : Integrable Y ν) (ht : Integrable T ν) (hz : Integrable Z ν)
    (hj : Integrable (fun x => Y x ^ p) ν)
    (hm : ∫ x, Y x ^ p ∂ν ≤ K*(∫ x, Y x ∂ν)^p) (hbp : 0 < ∫ x, T x ∂ν) :
    (8*B)⁻¹*((∫ x, T x ∂ν)⁻¹*(∫ x, Y x ∂ν)) ≤ ∫ x, Z x ∂ν := by
  let a := ∫ x, Y x ∂ν
  let b := ∫ x, T x ∂ν
  change 0 < b at hbp
  have ha : 0 ≤ a := integral_nonneg_of_ae (hy.mono fun x h => h.1)
  have hZ : 0 ≤ ∫ x, Z x ∂ν := integral_nonneg_of_ae (hy.mono fun x h => by
    rw [h.2.2]; exact mul_nonneg (inv_pos.mpr h.2.1).le h.1)
  change (8*B)⁻¹*(b⁻¹*a) ≤ _
  rcases ha.eq_or_lt with ha|ha
  · rw [← ha, mul_zero, mul_zero]; exact hZ
  let R := (B*a)^(p-1)
  have hr : 0 < R := by unfold R; positivity
  have hle : ∀ᵐ x ∂ν, Y x ≤ (4*B*b)*Z x + R⁻¹*(Y x ^ p) + (a/(4*b))*T x := by
    filter_upwards [hy] with x hx
    obtain ⟨h1,h2,h3⟩ := hx
    have h4 : 0 ≤ Z x := by rw [h3]; positivity
    have h5 : 0 ≤ R⁻¹*(Y x^p) := by positivity
    have h6 : 0 ≤ (a/(4*b))*T x := by positivity
    rcases le_total (B*a) (Y x) with h|h
    · refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) ?_) h6
      rw [le_inv_mul_iff₀ hr]
      exact (mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) h
        (by linarith : 0 ≤ p-1)) h1).trans (by
          rw [← rpow_add_one (lt_of_lt_of_le (by positivity) h).ne',sub_add_cancel])
    rcases le_total (T x) (4*B*b) with g|g
    · refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ h5) h6
      calc
        _ = T x*Z x := by rw [h3,mul_inv_cancel_left₀ h2.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right g h4
    · refine le_add_of_nonneg_of_le (by positivity) (h.trans ?_)
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left g ha.le]
  have h := integral_mono_ae hi (((hz.const_mul (4*B*b)).add (hj.const_mul R⁻¹)).add
    (ht.const_mul (a/(4*b)))) hle
  rw [integral_add' ((hz.const_mul (4*B*b)).add (hj.const_mul R⁻¹))
    (ht.const_mul (a/(4*b))),integral_add' (hz.const_mul (4*B*b)) (hj.const_mul R⁻¹),
    integral_const_mul,integral_const_mul,integral_const_mul] at h
  have hR : R⁻¹*(∫ x, Y x^p ∂ν) ≤ a/4 := by
    rw [inv_mul_le_iff₀ hr]
    refine hm.trans ?_
    change K*a^p ≤ _
    unfold R
    rw [mul_rpow hb.le ha.le]
    have he : a^(p-1)*a = a^p := by rw [← rpow_add_one ha.ne',sub_add_cancel]
    nlinarith only [mul_le_mul_of_nonneg_right hk (rpow_nonneg ha.le p),
      congrArg (fun t => B^(p-1)*t) he]
  rw [inv_mul_le_iff₀ (by positivity),inv_mul_le_iff₀ hbp]
  have he : a/(4*b)*b = a/4 := by field_simp
  change a ≤ 4*B*b*(∫ x, Z x ∂ν) + R⁻¹*(∫ x, Y x^p ∂ν) + a/(4*b)*b at h
  linarith

def mean (ν : Measure (Mat d)) (f : Mat d → Mat d) : Mat d := fun i j => ∫ x, f x i j ∂ν

theorem mean_quad (ν : Measure (Mat d)) (f : Mat d → Mat d)
    (hi : ∀ i j, Integrable (fun x => f x i j) ν) (v : Vec d) :
    ∫ x, v ⬝ᵥ (f x *ᵥ v) ∂ν = v ⬝ᵥ (mean ν f *ᵥ v) := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mean]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    ((hi i j).mul_const (v j)).const_mul (v i)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => ((hi i j).mul_const (v j)).const_mul (v i))]
  simp_rw [integral_const_mul,integral_mul_const]

theorem clip_entries (ν : Measure Ω) [IsFiniteMeasure ν] (X : Ω → Mat d)
    (hx : Measurable X) (hn : ∀ᵐ x ∂ν, 0 ≤ X x) (i j : Fin d) :
    Integrable (fun x => clip (X x) i j) ν := by
  apply (integrable_const (1:ℝ)).mono'
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (clip_measurable X hx))).aestronglyMeasurable
  filter_upwards [hn] with x h
  rw [Real.norm_eq_abs]
  exact matrix_scalar_entry_bound _ 1 (clip_bounds _ h).1 (by rw [one_smul]; exact (clip_bounds _ h).2.1) i j

abbrev law (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (X : Ω → Mat d) :
    @Kernel Ω (Mat d) m inferInstance :=
  @condDistrib Ω Ω (Mat d) _ _ _ mΩ m X id μ _

theorem law_psd (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (X : Ω → Mat d) (hx : Measurable X) (hn : ∀ x, 0 ≤ X x) :
    ∀ᵐ ω ∂μ, ∀ᵐ x ∂law μ m X ω, 0 ≤ x := by
  let S := {x : Mat d | ¬ 0 ≤ x}
  have hs : MeasurableSet S := by simpa [S] using matrix_order_failure_measurable (fun x : Mat d => -x) measurable_id.neg 0
  have hid : @Measurable Ω Ω mΩ m id := measurable_id'' hm
  have h := condDistrib_ae_eq_condExp (μ:=μ) hid hx hs
  have he : X ⁻¹' S = ∅ := Set.eq_empty_of_forall_notMem fun x h => h (hn x)
  simp only [he,Set.indicator_empty,condExp_zero,Pi.zero_apply,id_eq] at h
  filter_upwards [h] with ω hω
  rw [show (fun _ : Ω => (0:ℝ)) = 0 from rfl, condExp_zero] at hω
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hω)

theorem law_clip (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (X : Ω → Mat d) (hx : Measurable X) (hn : ∀ x, 0 ≤ X x) :
    ∀ᵐ ω ∂μ, conditionalMatrix m μ (fun x => clip (X x)) ω = mean (law μ m X ω) clip := by
  have hid : @Measurable Ω Ω mΩ m id := measurable_id'' hm
  have h (i j : Fin d) : ∀ᵐ ω ∂μ, μ[fun x => clip (X x) i j|m] ω =
      mean (law μ m X ω) clip i j := by
    have hf : Measurable (fun x : Mat d => clip x i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (clip_measurable id measurable_id))
    have h := condExp_ae_eq_integral_condDistrib (μ:=μ) hid hx.aemeasurable hf.stronglyMeasurable
      (clip_entries μ X hx (ae_of_all μ hn) i j)
    rw [MeasurableSpace.comap_id] at h
    exact h
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with ω hω
  exact Matrix.ext fun i j => hω i j

theorem mean_measurable (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (X : Ω → Mat d) :
    Measurable (fun ω => mean (law μ m X ω) id) := by
  have aux (i j : Fin d) : Measurable[m] (fun ω => mean (law μ m X ω) id i j) := by
    have hf : @Measurable (Ω × Mat d) ℝ (m.prod inferInstance) _ (fun x => x.2 i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
    exact (StronglyMeasurable.integral_condDistrib (μ := μ) (X := id) (Y := X) (mβ:=m)
      hf.stronglyMeasurable).measurable
  exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => (aux i j).mono hm le_rfl

theorem entries (ν : Measure (Mat d)) (hn : ∀ᵐ x ∂ν, 0 ≤ x)
    (hi : ∀ i, Integrable (fun x : Mat d => x i i) ν) (i j : Fin d) :
    Integrable (fun x : Mat d => x i j) ν := by
  apply (integrable_finset_sum Finset.univ (fun i _ => hi i)).mono'
    ((measurable_pi_apply j).comp (measurable_pi_apply i)).aestronglyMeasurable
  filter_upwards [hn] with x h
  rw [Real.norm_eq_abs]
  exact matrix_scalar_entry_bound _ _ h (positive_matrix_le_trace _ h.posSemidef) i j

def direction (ν : Measure (Mat d)) (v : Vec d) (p K : ℝ) : Prop :=
  Integrable (fun x => v ⬝ᵥ (x *ᵥ v)) ν ∧
  Integrable (fun x => (v ⬝ᵥ (x *ᵥ v)) ^ p) ν ∧
  ∫ x, (v ⬝ᵥ (x *ᵥ v)) ^ p ∂ν ≤ K * (∫ x, v ⬝ᵥ (x *ᵥ v) ∂ν)^p

-- main.tex 694–699. Only countably many directions need a common exceptional set.
theorem law_order (ν : Measure (Mat d)) [IsProbabilityMeasure ν]
    (hn : ∀ᵐ x ∂ν, 0 ≤ x) (p K B : ℝ) (hp : 1 < p) (hb : 0 < B) (hk : 4*K ≤ B^(p-1))
    (hi : ∀ i, Integrable (fun x : Mat d => x i i) ν)
    (hq : ∀ q : Fin d → ℚ, direction ν (fun i => q i) p K) :
    (8*B)⁻¹ • clip (mean ν id) ≤ mean ν clip := by
  have he := entries ν hn hi
  have hc := clip_entries ν id measurable_id hn
  have hT : Integrable (fun x : Mat d => x.trace) ν :=
    integrable_finset_sum Finset.univ (fun i _ => hi i)
  have ht : ∫ x, 1 + x.trace ∂ν = 1 + (mean ν id).trace := by
    rw [integral_add (integrable_const _) hT]
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,trace,diag_apply]
    exact congrArg (fun z : ℝ => 1 + z) (integral_finset_sum Finset.univ (fun i _ => hi i))
  have hb' : 0 < ∫ x, 1 + x.trace ∂ν := by
    rw [integral_add (integrable_const _) hT, integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    exact add_pos_of_pos_of_nonneg one_pos (integral_nonneg_of_ae
      (hn.mono fun x h => h.posSemidef.trace_nonneg))
  have hsym (f : Mat d → Mat d) (hf : ∀ᵐ x ∂ν, 0 ≤ f x) : (mean ν f).IsHermitian := by
    ext i j
    rw [conjTranspose_apply,star_trivial]
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    simpa only [conjTranspose_apply,star_trivial] using
      congrArg (fun A : Mat d => A i j) hx.posSemidef.isHermitian.eq
  apply Matrix.le_iff.mpr
  constructor
  · have h1 := hsym id hn
    have h2 := hsym clip (hn.mono fun x h => (clip_bounds _ h).1)
    unfold IsHermitian at *
    rw [conjTranspose_sub,h2,clip,conjTranspose_smul,conjTranspose_smul,star_trivial,star_trivial,h1]
  intro v
  rw [star_trivial,sub_mulVec,dotProduct_sub]
  apply sub_nonneg.mpr
  refine quadratic_mono_of_rational _ _ ?_ v
  intro q
  let u : Vec d := fun i => q i
  obtain ⟨hy,hj,hm⟩ := hq q
  have h := clipped_integral ν (fun x => u ⬝ᵥ (x *ᵥ u)) (fun x => 1 + x.trace)
    (fun x => u ⬝ᵥ (clip x *ᵥ u)) p K B hp hb hk (by
      filter_upwards [hn] with x hx
      exact ⟨by simpa only [star_trivial] using hx.posSemidef.2 u,
        add_pos_of_pos_of_nonneg one_pos hx.posSemidef.trace_nonneg,
        by rw [clip,smul_mulVec,dotProduct_smul,smul_eq_mul]⟩)
    hy ((integrable_const _).add hT) (matrix_quadratic_integrable ν clip hc u) hj hm hb'
  have he' := mean_quad ν id he u
  simp only [id_eq] at he'
  rw [ht,he',mean_quad ν clip hc u] at h
  simpa only [clip,smul_mulVec,dotProduct_smul,smul_eq_mul] using h

-- main.tex 686–706. The law is conditional on F_(i-h), including for unbounded entries.
theorem gramtail (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (hd : 0 < d) (h : ℕ) (hh : 0 < h) (p K : ℝ) (hp : 1 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ → Ω → Mat d, (∀ i, Measurable[F i] (X i)) →
    (∀ i ω, 0 ≤ X i ω) →
    (∀ i ≥ h, ∀ v : Vec d, ∀ᵐ ω ∂μ, direction (law μ (F (i-h)) (X i) ω) v p K) →
    (fun _ => (7:ℝ)/8) ≤ᵐ[μ]
    μ[({ω | ∀ N, c • (∑ i ∈ Finset.Ico h N, clip (mean (law μ (F (i-h)) (X i) ω) id))
      - (∑ i ∈ Finset.Ico h N, X i ω) ≤
      ((h:ℝ)*matrixLowerRadius d ((1/8)/h)) • (1:Mat d)}.indicator (fun _ => (1:ℝ))) | F 0] := by
  let B := (1+|4*K|)^((p-1)⁻¹)
  have hb : 0 < B := by unfold B; positivity
  have hk : 4*K ≤ B^(p-1) := by
    unfold B
    rw [Real.rpow_inv_rpow (by positivity) (by linarith)]
    linarith [le_abs_self (4*K)]
  have hex : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨(1-Real.exp (-1))*(8*B)⁻¹,by positivity,?_⟩
  intro X hx hn hq
  have hm (i : ℕ) := (hx i).mono (F.le i) le_rfl
  rw [show (7:ℝ)/8 = 1 - 1/8 by norm_num]
  refine delayed_comparison μ F hd h hh X
    (fun i ω => clip (mean (law μ (F (i-h)) (X i) ω) id))
    (fun i ω => clip (X i ω)) hm
    (fun i => clip_measurable _ (mean_measurable _ μ (F.le _) _))
    (fun i => (clip_measurable (mΩ := F i) _ (hx i)).stronglyMeasurable)
    (fun i ω => (clip_bounds _ (hn i ω)).1)
    (fun i ω => (clip_bounds _ (hn i ω)).2.1)
    (fun i ω => (clip_bounds _ (hn i ω)).2.2) (8*B)⁻¹ ?_ _ (by norm_num)
  intro i hi
  filter_upwards [law_psd _ μ (F.le (i-h)) _ (hm i) (hn i),
    law_clip _ μ (F.le (i-h)) _ (hm i) (hn i),
    ae_all_iff.mpr fun j : Fin d => hq i hi (Pi.single j 1),
    ae_all_iff.mpr fun q : Fin d → ℚ => hq i hi (fun j => q j)] with ω h0 hc hj hr
  rw [hc]
  apply law_order _ h0 p K B hp hb hk _ hr
  intro j
  simpa using (hj j).1

end
end TAC.Delayed
