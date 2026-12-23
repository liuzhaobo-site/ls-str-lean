import Paper.LSModel
import LegacyPaper002.GrowthRLS
import LegacyPaper002.FirProfile
import LegacyPaper002.SpectralSum

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology BigOperators
namespace GramCov.LocalEnergy

noncomputable def actualGain {d : ℕ} (A : Mat d) (φ : ℕ → Vec d) (n : ℕ) : Vec d :=
  (1+Paper002.leverage (Paper002.information A φ n) (φ n))⁻¹ •
    ((Paper002.information A φ n)⁻¹ *ᵥ φ n)

theorem actual_gain_prefix_budget {d : ℕ} (A : Mat d) (φ : ℕ → Vec d)
    (hA : A.PosDef) (N : ℕ) :
    (∑ j ∈ Finset.range N,coordinateSquare (actualGain A φ j))≤Matrix.trace A⁻¹ := by
  apply (Finset.sum_le_sum (fun j hj => show coordinateSquare (actualGain A φ j)≤
      coordinateSquare ((Paper002.information A φ j)⁻¹ *ᵥ φ j)/
        (1+Paper002.leverage (Paper002.information A φ j) (φ j)) from ?_)).trans
      (FirStoppedScore.inverse_gain_square_sum A φ hA N)
  let h := Paper002.leverage (Paper002.information A φ j) (φ j)
  have hh : 0≤h := Paper002.leverage_nonnegative _ _ (Paper002.information_positive_all A φ hA j)
  have hd : 0<1+h := by linarith
  have heq : coordinateSquare (actualGain A φ j)=
      coordinateSquare ((Paper002.information A φ j)⁻¹ *ᵥ φ j)/(1+h)^2 := by
    simp only [actualGain,coordinateSquare,Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum]
    rw [div_eq_mul_inv,inv_pow]
    ring
  rw [heq]
  apply div_le_div_of_nonneg_left (Finset.sum_nonneg (fun i _ => sq_nonneg _)) hd
  nlinarith

theorem prior_inverse_trace_bound {d : ℕ} (A : Mat d) (hA : A.PosDef) (L : ℝ)
    (hL : 0<L) (hlower : ∀ x : Vec d,L*coordinateSquare x≤x ⬝ᵥ (A *ᵥ x)) :
    Matrix.trace A⁻¹≤(d : ℝ)/L := by
  classical
  calc
    _ = ∑ i : Fin d,(Pi.single i 1) ⬝ᵥ (A⁻¹ *ᵥ Pi.single i 1) := by
      simp [Matrix.trace,Matrix.diag]
    _ ≤ ∑ i : Fin d,(1:ℝ)/L := Finset.sum_le_sum (fun i _ => by
      simpa [coordinateSquare,Pi.single_apply] using Paper002.Moment.inverse_quadratic_lower_bound A hA L hL hlower (Pi.single i 1))
    _ = _ := by simp [div_eq_mul_inv]

theorem actual_gain_series_budget {d : ℕ} (A : Mat d) (φ : ℕ → Vec d)
    (hA : A.PosDef) (L : ℝ) (hL : 0<L)
    (hlower : ∀ x : Vec d,L*coordinateSquare x≤x ⬝ᵥ (A *ᵥ x)) :
    Summable (fun j => coordinateSquare (actualGain A φ j)) ∧
      (∑' j,coordinateSquare (actualGain A φ j))≤(d : ℝ)/L := by
  have hn (j : ℕ) : 0≤coordinateSquare (actualGain A φ j) := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hb (N : ℕ) := (actual_gain_prefix_budget A φ hA N).trans (prior_inverse_trace_bound A hA L hL hlower)
  exact ⟨summable_of_sum_range_le hn hb,Real.tsum_le_of_sum_range_le hn hb⟩

theorem predictable_noise_series_budget {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (a w : ℕ → Ω → ℝ) (B : Ω → ℝ) (κ : ℝ) (hκ : 0≤κ)
    (ha : ∀ j,Measurable[F j] (a j)) (han : ∀ j ω,0≤a j ω)
    (hw : ∀ j,Measurable (w j)) (hB : Measurable[F 0] B)
    (hbudget : ∀ N ω,(∑ j ∈ Finset.range N,a j ω)≤B ω)
    (hvar : ∀ j,positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal ((w j ω)^2))≤ᵐ[μ]
      fun _ => ENNReal.ofReal κ) :
    positiveConditionalMoment (F 0) μ
      (fun ω => ∑' j,ENNReal.ofReal (a j ω*(w j ω)^2))≤ᵐ[μ]
        fun ω => ENNReal.ofReal (κ*B ω) := by
  let Y : ℕ → Ω → ℝ≥0∞ := fun j ω => ENNReal.ofReal (a j ω*(w j ω)^2)
  let V : ℕ → Ω → ℝ≥0∞ := fun j ω => ENNReal.ofReal (κ*a j ω)
  have hY (j : ℕ) : Measurable (Y j) := (((ha j).mono (F.le j) le_rfl).mul ((hw j).pow_const 2)).ennreal_ofReal
  have hV (j : ℕ) : Measurable[F j] (V j) := (measurable_const.mul (ha j)).ennreal_ofReal
  have hc (j : ℕ) : positiveConditionalMoment (F j) μ (Y j)≤ᵐ[μ]V j := by
    have hp := positive_moment_pullout (F j) μ (F.le j)
      (fun ω => ENNReal.ofReal ((w j ω)^2)) (fun ω => ENNReal.ofReal (a j ω))
      ((hw j).pow_const 2).ennreal_ofReal (ha j).ennreal_ofReal
    have he : Y j=(fun ω => ENNReal.ofReal (a j ω)*ENNReal.ofReal ((w j ω)^2)) := by
      funext ω
      exact ENNReal.ofReal_mul (han j ω)
    rw [he]
    filter_upwards [hp,hvar j] with ω hp hv
    rw [hp]
    exact (mul_le_mul_left' hv _).trans_eq (by
      dsimp only [V]
      rw [←ENNReal.ofReal_mul (han j ω),mul_comm])
  have hb (ω : Ω) : (∑' j,V j ω)≤ENNReal.ofReal (κ*B ω) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro N
    have he : (∑ j ∈ Finset.range N,V j ω)=ENNReal.ofReal (κ*(∑ j ∈ Finset.range N,a j ω)) := by
      change (∑ j ∈ Finset.range N,ENNReal.ofReal (κ*a j ω))=_
      rw [Finset.mul_sum]
      symm
      exact ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hκ (han j ω))
    rw [he]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hbudget N ω) hκ)
  apply positive_moment_le_of_integrals (F 0) μ (F.le 0) _ _
    (Measurable.ennreal_tsum hY) (measurable_const.mul hB).ennreal_ofReal
  intro S hS
  calc
    _ = ∑' j,∫⁻ ω in S,Y j ω ∂μ := lintegral_tsum (fun j => (hY j).aemeasurable)
    _ = ∑' j,∫⁻ ω in S,positiveConditionalMoment (F j) μ (Y j) ω ∂μ := by
      apply tsum_congr
      intro j
      exact (positive_moment_set_integral (F j) μ (F.le j) (Y j) (hY j) S (F.mono (Nat.zero_le j) _ hS)).symm
    _ ≤ ∑' j,∫⁻ ω in S,V j ω ∂μ := ENNReal.tsum_le_tsum (fun j => lintegral_mono_ae (ae_restrict_of_ae (hc j)))
    _ = ∫⁻ ω in S,∑' j,V j ω ∂μ := (lintegral_tsum (fun j => ((hV j).mono (F.le j) le_rfl).aemeasurable)).symm
    _ ≤ _ := lintegral_mono hb


theorem actual_gain_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (F : Filtration ℕ mΩ) (A : Ω → Mat d) (φ : ℕ → Ω → Vec d)
    (hA : Measurable[F 0] A) (hφ : ∀ j,Measurable[F j] (φ j)) (n : ℕ) :
    Measurable[F n] (fun ω => actualGain (A ω) (fun j => φ j ω) n) := by
  have hi := GramCov.RLS.information_adapted_initial F A φ hA hφ n
  letI : MeasurableSpace Ω := F n
  have hv := Paper002.measurable_matrix_mulVec d _ _ ((Paper002.measurable_matrix_inverse d).comp hi) (hφ n)
  have hh := Paper002.measurable_dot_product d _ _ (hφ n) hv
  exact (measurable_const.add hh).inv.smul hv

theorem actual_gain_noise_square {d : ℕ} (A : Mat d) (φ : ℕ → Vec d) (n : ℕ) (w : ℝ) :
    coordinateSquare (w • actualGain A φ n)=coordinateSquare (actualGain A φ n)*w^2 := by
  simp only [coordinateSquare,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem actual_noise_update_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (A : Ω → Mat d) (φ : ℕ → Ω → Vec d) (L : Ω → ℝ)
    (hAm : Measurable[F 0] A) (hA : ∀ ω,(A ω).PosDef)
    (hφ : ∀ j,Measurable[F j] (φ j)) (hLm : Measurable[F 0] L) (hL : ∀ ω,0<L ω)
    (hlower : ∀ ω x,L ω*coordinateSquare x≤x ⬝ᵥ (A ω *ᵥ x))
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w j)) (κ : ℝ) (hκ : 0<κ)
    (hvar : ∀ j,μ[(fun ω => (w j ω)^2)|F j]=ᵐ[μ] fun _ => κ) :
    positiveConditionalMoment (F 0) μ
      (fun ω => ∑' j,ENNReal.ofReal (coordinateSquare
        (w j ω • actualGain (A ω) (fun k => φ k ω) j)))≤ᵐ[μ]
      fun ω => ENNReal.ofReal (κ*((d : ℝ)/L ω)) := by
  have hg (j : ℕ) := actual_gain_predictable F A φ hAm hφ j
  have ha (j : ℕ) : Measurable[F j] (fun ω => coordinateSquare (actualGain (A ω) (fun k => φ k ω) j)) := by
    letI : MeasurableSpace Ω := F j
    simpa only [coordinate_square_euclidean] using (euclidean_norm_measurable _ (hg j)).pow_const 2
  have hb : Measurable[F 0] (fun ω => (d : ℝ)/L ω) := measurable_const.div hLm
  have hv (j : ℕ) : positiveConditionalMoment (F j) μ (fun ω => ENNReal.ofReal ((w j ω)^2))≤ᵐ[μ]
      fun _ => ENNReal.ofReal κ := by
    have hp := positive_moment_ofReal (F j) μ (F.le j) (fun ω => (w j ω)^2)
      (((hw j).mono (F.le (j+1)) le_rfl).pow_const 2)
      (GramCov.NoiseSquare.square_integrable_of_positive_conditional_variance F w κ hκ hvar j)
      (ae_of_all μ (fun ω => sq_nonneg _))
    filter_upwards [hp,hvar j] with ω hp hv
    exact (hp.trans (congrArg ENNReal.ofReal hv)).le
  simpa only [actual_gain_noise_square] using predictable_noise_series_budget μ F
    (fun j ω => coordinateSquare (actualGain (A ω) (fun k => φ k ω) j)) w
    (fun ω => (d : ℝ)/L ω) κ hκ.le ha
    (fun j ω => Finset.sum_nonneg (fun i _ => sq_nonneg _))
    (fun j => (hw j).mono (F.le (j+1)) le_rfl) hb
    (fun N ω => (actual_gain_prefix_budget (A ω) (fun k => φ k ω) (hA ω) N).trans
      (prior_inverse_trace_bound (A ω) (hA ω) (L ω) (hL ω) (hlower ω))) hv


theorem nonnegative_series_of_positive_budget {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (f : ℕ → Ω → ℝ) (hf : ∀ j,Measurable (f j)) (hfn : ∀ j ω,0≤f j ω)
    (B : Ω → ℝ) (C : ℝ) (hB : Measurable[m] B) (hBn : ∀ ω,0≤B ω)
    (hBC : ∀ ω,B ω≤C)
    (hce : positiveConditionalMoment m μ (fun ω => ∑' j,ENNReal.ofReal (f j ω))≤ᵐ[μ]
      fun ω => ENNReal.ofReal (B ω)) :
    (∀ᵐ ω∂μ,Summable (fun j => f j ω)) ∧
    Integrable (fun ω => ∑' j,f j ω) μ ∧
    μ[(fun ω => ∑' j,f j ω)|m]≤ᵐ[μ]B := by
  let X := fun ω => ∑' j,ENNReal.ofReal (f j ω)
  let G := fun ω => (X ω).toReal
  have hX : Measurable X := Measurable.ennreal_tsum (fun j => (hf j).ennreal_ofReal)
  have hG : Measurable G := hX.ennreal_toReal
  have hxint : (∫⁻ ω,X ω ∂μ)≠⊤ := by
    have he := positive_moment_set_integral m μ hm X hX Set.univ MeasurableSet.univ
    simp only [Measure.restrict_univ] at he
    apply ne_top_of_le_ne_top (show ENNReal.ofReal C*μ Set.univ≠⊤ from ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))
    calc
      _ = ∫⁻ ω,positiveConditionalMoment m μ X ω ∂μ := he.symm
      _ ≤ ∫⁻ ω,ENNReal.ofReal (B ω) ∂μ := lintegral_mono_ae hce
      _ ≤ ∫⁻ ω,ENNReal.ofReal C ∂μ := lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (hBC ω))
      _ = _ := lintegral_const _
  have hxt : ∀ᵐ ω∂μ,X ω<⊤ := ae_lt_top' hX.aemeasurable hxint
  have hs : ∀ᵐ ω∂μ,Summable (fun j => f j ω) := by
    filter_upwards [hxt] with ω hx
    have he : (∑' j,((‖f j ω‖₊ : NNReal):ℝ≥0∞))≠⊤ := by
      have heq : (∑' j,((‖f j ω‖₊ : NNReal):ℝ≥0∞))=X ω := by
        apply tsum_congr
        intro j
        exact Real.enorm_eq_ofReal (hfn j ω)
      rw [heq]
      exact hx.ne
    have hn : Summable (fun j => (‖f j ω‖₊ : ℝ)) := (ENNReal.tsum_coe_ne_top_iff_summable_coe).mp he
    exact hn.of_norm
  have hGe : G=ᵐ[μ]fun ω => ∑' j,f j ω := by
    filter_upwards [hs] with ω hs
    dsimp only [G,X]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun j => hfn j ω) hs,ENNReal.toReal_ofReal (tsum_nonneg (fun j => hfn j ω))]
  have hGn (ω : Ω) : 0≤G ω := ENNReal.toReal_nonneg
  have hGI : Integrable G μ := by
    refine ⟨hG.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all μ hGn)).mpr ?_⟩
    exact lt_of_le_of_lt (lintegral_mono (fun ω => ENNReal.ofReal_toReal_le)) (lt_top_iff_ne_top.mpr hxint)
  have hpc := positive_moment_ofReal m μ hm G hG hGI (ae_of_all μ hGn)
  have hmon := positive_moment_mono m μ hm (fun ω => ENNReal.ofReal (G ω)) X hG.ennreal_ofReal hX
    (ae_of_all μ (fun ω => ENNReal.ofReal_toReal_le))
  have hbound : μ[G|m]≤ᵐ[μ]B := by
    filter_upwards [hpc,hmon,hce] with ω hp hm hb
    have hh : ENNReal.ofReal (μ[G|m] ω)≤ENNReal.ofReal (B ω) := hp.symm.le.trans (hm.trans hb)
    exact (ENNReal.ofReal_le_ofReal_iff (hBn ω)).mp hh
  exact ⟨hs,hGI.congr hGe,(condExp_congr_ae hGe).symm.le.trans hbound⟩


theorem actual_noise_update_series {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (A : Ω → Mat d) (φ : ℕ → Ω → Vec d) (L : Ω → ℝ)
    (hAm : Measurable[F 0] A) (hA : ∀ ω,(A ω).PosDef)
    (hφ : ∀ j,Measurable[F j] (φ j)) (hLm : Measurable[F 0] L) (hL : ∀ ω,1≤L ω)
    (hlower : ∀ ω x,L ω*coordinateSquare x≤x ⬝ᵥ (A ω *ᵥ x))
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w j)) (κ : ℝ) (hκ : 0<κ)
    (hvar : ∀ j,μ[(fun ω => (w j ω)^2)|F j]=ᵐ[μ] fun _ => κ) :
    let f:=fun j ω => coordinateSquare (w j ω • actualGain (A ω) (fun k => φ k ω) j);
    (∀ᵐ ω∂μ,Summable (fun j => f j ω)) ∧
    Integrable (fun ω => ∑' j,f j ω) μ ∧
    μ[(fun ω => ∑' j,f j ω)|F 0]≤ᵐ[μ]fun ω => κ*((d : ℝ)/L ω) := by
  dsimp only
  have hLp (ω : Ω) : 0<L ω := lt_of_lt_of_le zero_lt_one (hL ω)
  have hf (j : ℕ) : Measurable (fun ω => coordinateSquare (w j ω • actualGain (A ω) (fun k => φ k ω) j)) := by
    simpa only [coordinate_square_euclidean] using (euclidean_norm_measurable _
      (((hw j).mono (F.le (j+1)) le_rfl).smul
        ((actual_gain_predictable F A φ hAm hφ j).mono (F.le j) le_rfl))).pow_const 2
  apply nonnegative_series_of_positive_budget (F 0) μ (F.le 0) _ hf
    (fun j ω => Finset.sum_nonneg (fun i _ => sq_nonneg _))
    (fun ω => κ*((d : ℝ)/L ω)) (κ*(d : ℝ))
    (measurable_const.mul (measurable_const.div hLm))
    (fun ω => mul_nonneg hκ.le (div_nonneg (Nat.cast_nonneg _) (hLp ω).le))
    (fun ω => mul_le_mul_of_nonneg_left (div_le_self (Nat.cast_nonneg d) (hL ω)) hκ.le)
  exact actual_noise_update_moment μ F A φ L hAm hA hφ hLm hLp hlower w hw κ hκ hvar

theorem conditional_nonnegative_series_tail {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (J B : Ω → ℝ) (hJ : Integrable J μ) (hJn : 0≤ᵐ[μ]J)
    (hce : μ[J|m]≤ᵐ[μ]B) (ε : ℝ) (hε : 0<ε)
    (E : Set Ω) (hE : MeasurableSet E) (hsub : ∀ᵐ ω∂μ,ω∈E→ε≤J ω) :
    μ[E.indicator (fun _ => (1 : ℝ))|m]≤ᵐ[μ]fun ω => B ω/ε := by
  have hdom : E.indicator (fun _ => (1 : ℝ))≤ᵐ[μ]fun ω => ε⁻¹*J ω := by
    filter_upwards [hJn,hsub] with ω hn hs
    by_cases he : ω∈E
    · rw [Set.indicator_of_mem he]
      exact (show (1 : ℝ)=ε⁻¹*ε from (inv_mul_cancel₀ hε.ne').symm).trans_le
        (mul_le_mul_of_nonneg_left (hs he) (inv_nonneg.mpr hε.le))
    · rw [Set.indicator_of_notMem he]
      exact mul_nonneg (inv_nonneg.mpr hε.le) hn
  have hmono := condExp_mono (m:=m) ((integrable_const (1 : ℝ)).indicator hE) (hJ.const_mul ε⁻¹) hdom
  have hp := condExp_smul (μ:=μ) ε⁻¹ J m
  filter_upwards [hmono,hp,hce] with ω hm hp hc
  change μ[(fun ω => ε⁻¹*J ω)|m] ω=ε⁻¹*μ[J|m] ω at hp
  rw [hp] at hm
  exact (hm.trans (mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hε.le))).trans_eq (by ring)


theorem actual_noise_update_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} (F : Filtration ℕ mΩ)
    (A : Ω → Mat d) (φ : ℕ → Ω → Vec d) (L : Ω → ℝ)
    (hAm : Measurable[F 0] A) (hA : ∀ ω,(A ω).PosDef)
    (hφ : ∀ j,Measurable[F j] (φ j)) (hLm : Measurable[F 0] L) (hL : ∀ ω,1≤L ω)
    (hlower : ∀ ω x,L ω*coordinateSquare x≤x ⬝ᵥ (A ω *ᵥ x))
    (w : ℕ → Ω → ℝ) (hw : ∀ j,Measurable[F (j+1)] (w j)) (κ : ℝ) (hκ : 0<κ)
    (hvar : ∀ j,μ[(fun ω => (w j ω)^2)|F j]=ᵐ[μ] fun _ => κ) (ε : ℝ) (hε : 0<ε) :
    μ[({ω | ∃ N : ℕ,ε<(∑ j ∈ Finset.range N,coordinateSquare
        (w j ω • actualGain (A ω) (fun k => φ k ω) j))}).indicator
      (fun _ => (1 : ℝ))|F 0]≤ᵐ[μ]fun ω => (κ*((d : ℝ)/L ω))/ε := by
  let f:=fun j ω => coordinateSquare (w j ω • actualGain (A ω) (fun k => φ k ω) j)
  have hn (j : ℕ) (ω : Ω) : 0≤f j ω := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hf (j : ℕ) : Measurable (f j) := by
    simpa only [f,coordinate_square_euclidean] using (euclidean_norm_measurable _
      (((hw j).mono (F.le (j+1)) le_rfl).smul
        ((actual_gain_predictable F A φ hAm hφ j).mono (F.le j) le_rfl))).pow_const 2
  have hh:=actual_noise_update_series μ F A φ L hAm hA hφ hLm hL hlower w hw κ hκ hvar
  dsimp only at hh
  apply conditional_nonnegative_series_tail (F 0) μ (F.le 0) (fun ω => ∑' j,f j ω)
    (fun ω => κ*((d : ℝ)/L ω)) hh.2.1
    (ae_of_all μ (fun ω => tsum_nonneg (fun j => hn j ω))) hh.2.2 ε hε
  · simp only [Set.setOf_exists]
    exact MeasurableSet.iUnion (fun N => measurableSet_lt measurable_const
      (Finset.measurable_sum _ (fun j _ => hf j)))
  · filter_upwards [hh.1] with ω hs
    rintro ⟨N,hN⟩
    exact hN.le.trans (hs.sum_le_tsum (Finset.range N) (fun j hj => hn j ω))

end GramCov.LocalEnergy
