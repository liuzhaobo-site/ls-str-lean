import Paper.MatrixMaxSource
namespace TAC
open GramCov Paper002 Paper002.Moment Matrix MeasureTheory Filter
open scoped MatrixOrder ProbabilityTheory ENNReal
set_option maxHeartbeats 1000000

-- main.tex 358–376. Uniform inverse square root score on finite horizons.
-- Applies directly to the noiseless predictable score with its Gram budget.
theorem score_new {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {d : ℕ} (F : Filtration ℕ mΩ) (B : ℕ → Ω → Mat d)
    (hBm : ∀ t,Measurable[F 0] (B t)) (hB : ∀ t ω,(B t ω).PosDef)
    (hmono : ∀ ω,Monotone (fun t => B t ω))
    (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1)))
    (K s C₂ Cₛ ε L : ℝ)
    (hK : 0≤K) (hs : 2<s) (hC₂ : 0≤C₂) (hCₛ : 0≤Cₛ) (hε : 0<ε) (hL : 1≤L)
    (hbudget : ∀ t ω,(∑ j ∈ Finset.range t, vecMulVec (v j ω) (v j ω))≤K • B t ω)
    (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
    (hsecond : ∀ j,positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (w (j+1) ω^2))≤ᵐ[μ] fun _ => ENNReal.ofReal C₂)
    (hhigh : ∀ j,positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cₛ)
    (T : ℕ) :
    let V := vectorConstant d s C₂ Cₛ * (d:ℝ)^(s/2)
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤
        |V*2^(s/2)/ε^s*K^(s/2)| *((1+1/(s/2-1))*L^(1-s/2))) ∧
      ∀ ω ∉ E, ∀ t ≤ T, ∀ k : ℕ, (2:ℝ)^k ≤ matrixmaxDetRatio B t ω →
        matrixmaxDetRatio B t ω < (2:ℝ)^(k+1) →
        ‖WithLp.toLp 2 (inverseSqrt (B t ω) *ᵥ predictableSum v w t ω)‖ ≤ ε*Real.sqrt (L+k) := by
  intro V
  let β := matrixmaxDetRatio B
  let a := fun k => matrixmaxLayerStart β T k
  let b := fun k => matrixmaxLayerEnd β T k
  have hβ : ∀ t,Measurable[F 0] (β t) := @matrixmax_det_ratio_measurable Ω (F 0) d B hBm
  have htimes := fun k => @matrixmax_layer_times_measurable Ω (F 0) β hβ T k
  let A := fun k ω => B (a k ω) ω
  have hAm (k) : Measurable[F 0] (A k) :=
    measurable_natural_selection (mΩ := F 0) B hBm (a k) (htimes k).1
  have hA k ω : (A k ω).PosDef := hB _ _
  let E := fun k => {ω | ∃ t : ℕ,t≤b k ω ∧ ε*Real.sqrt (L+(k:ℝ))≤
    ‖WithLp.toLp 2 (inverseSqrt (A k ω) *ᵥ predictableSum v w t ω)‖}
  have he (k) : MeasurableSet (E k) := by
    unfold E
    rw [Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro t
    have hn : Measurable (predictableSum v w t) := Finset.measurable_sum _ fun j _ =>
      ((hw j).mono (F.le _) le_rfl).smul ((hv j).mono (F.le _) le_rfl)
    have hm := (inverse_sqrt_measurable (mΩ:=F 0) _ (hAm k) (hA k)).mono (F.le 0) le_rfl
    exact (measurableSet_le measurable_const ((htimes k).2.mono (F.le 0) le_rfl)).inter
      (measurableSet_le measurable_const (euclidean_norm_measurable _
        (Paper002.measurable_matrix_mulVec _ _ _ hm hn)))
  refine ⟨⋃ k,E k,MeasurableSet.iUnion he,?_,?_⟩
  · have hp : 0<L := by linarith
    have hu := matrixmax_conditional_power_layer_union (F 0) μ (F.le _) E he L (s/2)
      |V*2^(s/2)/ε^s*K^(s/2)| hL (by linarith) (abs_nonneg _) 0
    simp only [Nat.sub_zero,Nat.cast_zero,zero_mul,zero_add] at hu
    apply hu
    intro k
    have ha := matrixmax_actual_whitened_score_tail μ F (A k) (hAm k) (hA k) v hv w hw
      (b k) (htimes k).2 (2*K) s C₂ Cₛ (ε*Real.sqrt (L+k)) (by positivity) hs hC₂ hCₛ
      (by positivity) (matrixmax_layer_gram_budget B hB hmono v K hK hbudget T k) hmean hsecond hhigh
    have hf := matrixmax_layer_probability_factor V K s ε 1 1 1 (L+k) hK hε
      zero_lt_one zero_lt_one zero_lt_one (by positivity)
    simp only [one_mul,mul_one,Real.one_rpow] at hf
    filter_upwards [ha] with ω hw'
    exact hw'.trans (hf.le.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  · intro ω hω t ht k hl hu
    have hwin := matrixmax_layer_window β T k t ω ht hl hu
    have hn : ‖WithLp.toLp 2 (inverseSqrt (A k ω) *ᵥ predictableSum v w t ω)‖ < ε*Real.sqrt (L+k) :=
      lt_of_not_ge fun hh => hω (Set.mem_iUnion.mpr ⟨k,t,hwin.2.1,hh⟩)
    refine le_trans ?_ hn.le
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [inverse_sqrt_energy _ (hB t ω),inverse_sqrt_energy _ (hA k ω)]
    apply inverse_quadratic_antitone _ _ (hA k ω) (hB t ω)
    intro x
    have hc := (Matrix.le_iff.mp (hmono ω hwin.1)).2 x
    simp only [star_trivial,Matrix.sub_mulVec,dotProduct_sub] at hc
    exact sub_nonneg.mp hc


-- main.tex 366–376. Convert determinant layers to the manuscript integer clock.
theorem score_clock {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {d : ℕ} (F : Filtration ℕ mΩ) (B : ℕ → Ω → Mat d)
    (hBm : ∀ t,Measurable[F 0] (B t)) (hB : ∀ t ω,(B t ω).PosDef)
    (hmono : ∀ ω,Monotone (fun t => B t ω))
    (v : ℕ → Ω → Vec d) (hv : ∀ j,Measurable[F j] (v j))
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w (j+1)))
    (K s C₂ Cₛ ε L : ℝ)
    (hK : 0≤K) (hs : 2<s) (hC₂ : 0≤C₂) (hCₛ : 0≤Cₛ) (hε : 0<ε) (hL : 1≤L)
    (hbudget : ∀ t ω,(∑ j ∈ Finset.range t, vecMulVec (v j ω) (v j ω))≤K • B t ω)
    (hmean : ∀ j,μ[w (j+1)|F j]=ᵐ[μ] fun _ => 0)
    (hsecond : ∀ j,positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (w (j+1) ω^2))≤ᵐ[μ] fun _ => ENNReal.ofReal C₂)
    (hhigh : ∀ j,positiveConditionalMoment (F j) μ
      (fun ω => ENNReal.ofReal (|w (j+1) ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cₛ)
    (C : ℝ) (hC : 0 ≤ C) (hCL : C ≤ L)
    (hLbound : ∀ ω,L • (1:Mat d)≤B 0 ω)
    (hupper : ∀ t ω,B t ω≤B 0 ω+(C*(t:ℝ)) • (1:Mat d))
    (T : ℕ) :
    let V := vectorConstant d s C₂ Cₛ * (d:ℝ)^(s/2)
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, μ[E.indicator (fun _ => (1:ℝ)) | F 0] ω ≤
        |V*2^(s/2)/ε^s*K^(s/2)| *((1+1/(s/2-1))*L^(1-s/2))) ∧
      ∀ ω ∉ E, ∀ t ≤ T,
        ‖WithLp.toLp 2 (inverseSqrt (B t ω) *ᵥ predictableSum v w t ω)‖ ≤
          ε*Real.sqrt (2*(1+d/Real.log 2))*Real.sqrt ⌊L+Real.log (1+(t:ℝ))⌋₊ := by
  intro V
  obtain ⟨E,he,hp,hu⟩ := score_new μ F B hBm hB hmono v hv w hw K s C₂ Cₛ ε L hK hs hC₂ hCₛ
    hε hL hbudget hmean hsecond hhigh T
  refine ⟨E,he,hp,?_⟩
  intro ω hω t ht
  have hβ : 1 ≤ matrixmaxDetRatio B t ω := by
    rw [← matrixmax_det_ratio_initial B hB ω]
    exact matrixmax_det_ratio_mono B hB hmono ω (Nat.zero_le t)
  obtain ⟨k,hlo,hhi⟩ := exists_nat_pow_near hβ (by norm_num : (1:ℝ)<2)
  refine (hu ω hω t ht k hlo hhi).trans ?_
  have hl : 0 < L := by linarith
  have hk := matrixmax_actual_layer_log_bound B hB hmono L C hl hC hLbound hupper t k ω hlo
  have ht' : C*t/L ≤ (t:ℝ) := (div_le_iff₀ hl).mpr (by nlinarith)
  have hx := Real.log_le_log (by positivity : 0 < 1+C*t/L) (add_le_add_left ht' 1)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy : (k:ℝ) ≤ (d / Real.log 2)*Real.log (1+t) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h2]
    exact hk.trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg d))
  let x := L+Real.log (1+(t:ℝ))
  have hz : 0 ≤ Real.log (1+(t:ℝ)) := Real.log_nonneg (by simp)
  have h1 : 1 ≤ x := by unfold x; linarith
  have hfl : 1 ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast (Nat.le_floor (by simpa using h1 : ((1:ℕ):ℝ) ≤ x))
  have hxx : x ≤ 2*(⌊x⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hmul : L+k ≤ 2*(1+d/Real.log 2)*(⌊x⌋₊:ℝ) := by
    have ha := mul_le_mul_of_nonneg_left hxx (show 0 ≤ 1+d/Real.log 2 by positivity)
    unfold x at ha
    nlinarith only [ha,hy,hz,show 0 ≤ d/Real.log 2*L by positivity]
  rw [mul_assoc,← Real.sqrt_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmul) hε.le
end TAC
