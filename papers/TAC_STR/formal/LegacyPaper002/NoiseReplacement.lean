import LegacyPaper002.GlobalProbability
import LegacyPaper002.ExampleProbability
import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false

namespace Paper002

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory

attribute [local instance] Classical.propDecidable

theorem positive_moment_unique {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X C : Ω → ℝ≥0∞) (hX : Measurable X) (hC : Measurable[m] C)
    (heq : ∀ S, MeasurableSet[m] S → ∫⁻ ω in S, C ω ∂μ = ∫⁻ ω in S, X ω ∂μ) :
    positiveConditionalMoment m μ X =ᵐ[μ] C := by
  have hOld := positive_moment_measurable m μ X
  apply ae_eq_of_ae_eq_trim (hm := hm)
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (m0 := m) (μ := μ.trim hm) hOld hC
  intro S hS _
  rw [← lintegral_indicator hS, ← lintegral_indicator hS,
    lintegral_trim hm (hOld.indicator hS), lintegral_trim hm (hC.indicator hS),
    lintegral_indicator (hm _ hS), lintegral_indicator (hm _ hS)]
  exact (positive_moment_set_integral m μ hm X hX S hS).trans (heq S hS).symm

theorem positive_moment_prod_fst {Ω Ξ : Type*}
    (m : MeasurableSpace Ω) (n : MeasurableSpace Ξ)
    [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : m ≤ mΩ) (hn : n ≤ mΞ)
    (X : Ω → ℝ≥0∞) (hX : Measurable X) :
    positiveConditionalMoment (m.prod n) (μ.prod ν) (fun z => X z.1) =ᵐ[μ.prod ν]
      fun z => positiveConditionalMoment m μ X z.1 := by
  have hmn : m.prod n ≤ mΩ.prod mΞ := by
    have hf : @Measurable (Ω × Ξ) Ω (mΩ.prod mΞ) m Prod.fst :=
      measurable_fst.mono le_rfl hm
    have hg : @Measurable (Ω × Ξ) Ξ (mΩ.prod mΞ) n Prod.snd :=
      measurable_snd.mono le_rfl hn
    simpa only [show (fun a : Ω × Ξ => (a.1, a.2)) = id from rfl,
      MeasurableSpace.comap_id] using (hf.prodMk hg).comap_le
  have hC := positive_moment_measurable m μ X
  apply positive_moment_unique (m.prod n) (μ.prod ν) hmn _ _
    (hX.comp measurable_fst) (hC.comp measurable_fst)
  intro S hS
  have hSa : MeasurableSet S := hmn _ hS
  rw [← lintegral_indicator hSa, ← lintegral_indicator hSa]
  rw [lintegral_prod_symm' _ ((hC.mono hm le_rfl).comp measurable_fst |>.indicator hSa),
    lintegral_prod_symm' _ ((hX.comp measurable_fst).indicator hSa)]
  apply lintegral_congr
  intro ξ
  have hslice : MeasurableSet[m] {ω | (ω, ξ) ∈ S} :=
    hS.preimage (measurable_id.prodMk measurable_const)
  simpa only [← lintegral_indicator (hm _ hslice), Set.indicator_comp_right] using
    positive_moment_set_integral m μ hm X hX {ω | (ω, ξ) ∈ S} hslice

theorem condExp_prod_fst {Ω Ξ : Type*}
    (m : MeasurableSpace Ω) (n : MeasurableSpace Ξ)
    [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : m ≤ mΩ) (hn : n ≤ mΞ)
    (X : Ω → ℝ) (hX : Integrable X μ) :
    (μ.prod ν)[(fun z => X z.1) | m.prod n] =ᵐ[μ.prod ν] fun z => (μ[X | m]) z.1 := by
  have hmn : m.prod n ≤ mΩ.prod mΞ := by
    have hf : @Measurable (Ω × Ξ) Ω (mΩ.prod mΞ) m Prod.fst :=
      measurable_fst.mono le_rfl hm
    have hg : @Measurable (Ω × Ξ) Ξ (mΩ.prod mΞ) n Prod.snd :=
      measurable_snd.mono le_rfl hn
    simpa only [show (fun a : Ω × Ξ => (a.1, a.2)) = id from rfl,
      MeasurableSpace.comap_id] using (hf.prodMk hg).comap_le
  have hC : Integrable (μ[X | m]) μ := integrable_condExp
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hmn (hX.comp_fst ν)
    (fun S _ _ => (hC.comp_fst ν).integrableOn) _
    ((stronglyMeasurable_condExp.comp_measurable measurable_fst).aestronglyMeasurable)
  intro S hS _
  have hSa : MeasurableSet S := hmn _ hS
  rw [← integral_indicator hSa, ← integral_indicator hSa,
    integral_prod_symm _ ((hC.comp_fst ν).indicator hSa),
    integral_prod_symm _ ((hX.comp_fst ν).indicator hSa)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ξ
  have hslice : MeasurableSet[m] {ω | (ω, ξ) ∈ S} :=
    hS.preimage (measurable_id.prodMk measurable_const)
  simpa only [← integral_indicator (hm _ hslice), Set.indicator_comp_right] using
    setIntegral_condExp hm hX hslice

theorem positive_moment_prod_snd {Ω Ξ : Type*}
    (m : MeasurableSpace Ω) (n : MeasurableSpace Ξ)
    [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : m ≤ mΩ) (hn : n ≤ mΞ)
    (X : Ξ → ℝ≥0∞) (hX : Measurable X) :
    positiveConditionalMoment (m.prod n) (μ.prod ν) (fun z => X z.2) =ᵐ[μ.prod ν]
      fun z => positiveConditionalMoment n ν X z.2 := by
  have hmn : m.prod n ≤ mΩ.prod mΞ := by
    have hf : @Measurable (Ω × Ξ) Ω (mΩ.prod mΞ) m Prod.fst :=
      measurable_fst.mono le_rfl hm
    have hg : @Measurable (Ω × Ξ) Ξ (mΩ.prod mΞ) n Prod.snd :=
      measurable_snd.mono le_rfl hn
    simpa only [show (fun a : Ω × Ξ => (a.1, a.2)) = id from rfl,
      MeasurableSpace.comap_id] using (hf.prodMk hg).comap_le
  have hC := positive_moment_measurable n ν X
  apply positive_moment_unique (m.prod n) (μ.prod ν) hmn _ _
    (hX.comp measurable_snd) (hC.comp measurable_snd)
  intro S hS
  have hSa : MeasurableSet S := hmn _ hS
  rw [← lintegral_indicator hSa, ← lintegral_indicator hSa]
  rw [lintegral_prod _ (((hC.mono hn le_rfl).comp measurable_snd).indicator hSa).aemeasurable,
    lintegral_prod _ ((hX.comp measurable_snd).indicator hSa).aemeasurable]
  apply lintegral_congr
  intro ω
  have hslice : MeasurableSet[n] {ξ | (ω, ξ) ∈ S} :=
    hS.preimage (measurable_const.prodMk measurable_id)
  simpa only [← lintegral_indicator (hn _ hslice), Set.indicator_comp_right] using
    positive_moment_set_integral n ν hn X hX {ξ | (ω, ξ) ∈ S} hslice

theorem condExp_prod_snd {Ω Ξ : Type*}
    (m : MeasurableSpace Ω) (n : MeasurableSpace Ξ)
    [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : m ≤ mΩ) (hn : n ≤ mΞ)
    (X : Ξ → ℝ) (hX : Integrable X ν) :
    (μ.prod ν)[(fun z => X z.2) | m.prod n] =ᵐ[μ.prod ν] fun z => (ν[X | n]) z.2 := by
  have hmn : m.prod n ≤ mΩ.prod mΞ := by
    have hf : @Measurable (Ω × Ξ) Ω (mΩ.prod mΞ) m Prod.fst :=
      measurable_fst.mono le_rfl hm
    have hg : @Measurable (Ω × Ξ) Ξ (mΩ.prod mΞ) n Prod.snd :=
      measurable_snd.mono le_rfl hn
    simpa only [show (fun a : Ω × Ξ => (a.1, a.2)) = id from rfl,
      MeasurableSpace.comap_id] using (hf.prodMk hg).comap_le
  have hC : Integrable (ν[X | n]) ν := integrable_condExp
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hmn (hX.comp_snd μ)
    (fun S _ _ => (hC.comp_snd μ).integrableOn) _
    ((stronglyMeasurable_condExp.comp_measurable measurable_snd).aestronglyMeasurable)
  intro S hS _
  have hSa : MeasurableSet S := hmn _ hS
  rw [← integral_indicator hSa, ← integral_indicator hSa,
    integral_prod _ ((hC.comp_snd μ).indicator hSa),
    integral_prod _ ((hX.comp_snd μ).indicator hSa)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  have hslice : MeasurableSet[n] {ξ | (ω, ξ) ∈ S} :=
    hS.preimage (measurable_const.prodMk measurable_id)
  simpa only [← integral_indicator (hn _ hslice), Set.indicator_comp_right] using
    setIntegral_condExp hn hX hslice

theorem positive_moment_piecewise {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (S : Set Ω) (hS : MeasurableSet[m] S) (X Y : Ω → ℝ≥0∞)
    (hX : Measurable X) (hY : Measurable Y) :
    positiveConditionalMoment m μ (S.piecewise X Y) =ᵐ[μ]
      S.piecewise (positiveConditionalMoment m μ X) (positiveConditionalMoment m μ Y) := by
  classical
  have hCX := positive_moment_measurable m μ X
  have hCY := positive_moment_measurable m μ Y
  apply positive_moment_unique m μ hm _ _ (hX.piecewise (hm _ hS) hY)
    (hCX.piecewise hS hCY)
  intro T hT
  rw [lintegral_piecewise (hm _ hS), lintegral_piecewise (hm _ hS)]
  rw [Measure.restrict_restrict (hm _ hS), Measure.restrict_restrict (hm _ hS.compl)]
  rw [positive_moment_set_integral m μ hm X hX _ (hS.inter hT),
    positive_moment_set_integral m μ hm Y hY _ (hS.compl.inter hT)]

theorem condExp_piecewise_same {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (S : Set Ω) (hS : MeasurableSet[m] S) (X Y : Ω → ℝ)
    (hX : Integrable X μ) (hY : Integrable Y μ) (c : ℝ)
    (hCX : μ[X | m] =ᵐ[μ] fun _ => c) (hCY : μ[Y | m] =ᵐ[μ] fun _ => c) :
    μ[S.piecewise X Y | m] =ᵐ[μ] fun _ => c := by
  classical
  have hid : S.piecewise X Y = S.indicator X + Sᶜ.indicator Y := by
    funext ω
    by_cases h : ω ∈ S <;> simp [h, Set.piecewise, Set.indicator]
  rw [hid]
  filter_upwards [condExp_add (hX.indicator (hm _ hS)) (hY.indicator (hm _ hS.compl)) m,
    condExp_indicator hX hS, condExp_indicator hY hS.compl, hCX, hCY] with ω ha hx hy hcx hcy
  rw [ha]
  change (μ[S.indicator X | m]) ω + (μ[Sᶜ.indicator Y | m]) ω = c
  rw [hx, hy]
  by_cases h : ω ∈ S <;> simp [h, hcx, hcy]

noncomputable def replacementKeep {Ω : Type*} (c : ℕ → Ω → ℝ≥0∞)
    (M : ℕ) (m : ℝ≥0∞) (n : ℕ) : Set Ω :=
  {ω | ∀ j, M ≤ j → j ≤ n → c j ω ≤ m}

noncomputable def replacementNoise {Ω : Type*} (w ξ : ℕ → Ω → ℝ)
    (c : ℕ → Ω → ℝ≥0∞) (M : ℕ) (m : ℝ≥0∞) (n : ℕ) : Ω → ℝ :=
  (replacementKeep c M m n).piecewise (w n) (ξ n)

theorem replacement_keep_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (c : ℕ → Ω → ℝ≥0∞)
    (hc : ∀ j, Measurable[F j] (c j)) (M n : ℕ) (m : ℝ≥0∞) :
    MeasurableSet[F n] (replacementKeep c M m n) := by
  simp only [replacementKeep, Set.setOf_forall]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.iInter
  intro hj
  exact measurableSet_le ((hc j).mono (F.mono hj) le_rfl) measurable_const

theorem replacement_stays_switched {Ω : Type*} (c : ℕ → Ω → ℝ≥0∞)
    (M : ℕ) (m : ℝ≥0∞) (n k : ℕ) (hn : n ≤ k) (ω : Ω)
    (hbad : ω ∉ replacementKeep c M m n) : ω ∉ replacementKeep c M m k := by
  intro hk
  exact hbad (fun j hM hj => hk j hM (hj.trans hn))

theorem replacement_before_start {Ω : Type*} (w ξ : ℕ → Ω → ℝ)
    (c : ℕ → Ω → ℝ≥0∞) (M n : ℕ) (m : ℝ≥0∞) (hn : n < M) :
    replacementNoise w ξ c M m n = w n := by
  funext ω
  unfold replacementNoise
  apply Set.piecewise_eq_of_mem
  exact fun j hM hj => False.elim (by omega)

theorem replacement_on_localization {Ω : Type*} (w ξ : ℕ → Ω → ℝ)
    (c : ℕ → Ω → ℝ≥0∞) (M : ℕ) (m : ℝ≥0∞) (ω : Ω)
    (hD : ∀ j, c j ω ≤ m) (n : ℕ) : replacementNoise w ξ c M m n ω = w n ω := by
  unfold replacementNoise
  exact Set.piecewise_eq_of_mem _ _ _ (fun j _ _ => hD j)

theorem replacement_closed_run {Ω : Type*} (w ξ : ℕ → Ω → ℝ)
    (c : ℕ → Ω → ℝ≥0∞) (M : ℕ) (m : ℝ≥0∞) (ω : Ω)
    (hD : ∀ j, c j ω ≤ m) (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (r : ℕ → ℝ) (n : ℕ) :
    closedRun p q truth s₀ r (fun j => replacementNoise w ξ c M m j ω) n =
      closedRun p q truth s₀ r (fun j => w j ω) n := by
  apply closed_run_prefix
  · exact fun _ _ => rfl
  · exact fun j _ => replacement_on_localization w ξ c M m ω hD j

theorem positive_moment_congr {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X Y : Ω → ℝ≥0∞) (hX : Measurable X) (hY : Measurable Y) (h : X =ᵐ[μ] Y) :
    positiveConditionalMoment m μ X =ᵐ[μ] positiveConditionalMoment m μ Y := by
  apply positive_moment_unique m μ hm X _ hX (positive_moment_measurable m μ Y)
  intro S hS
  exact (positive_moment_set_integral m μ hm Y hY S hS).trans
    (lintegral_congr_ae (ae_restrict_of_ae h.symm))

theorem positive_moment_const {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (c : ℝ≥0∞) : positiveConditionalMoment m μ (fun _ => c) =ᵐ[μ] fun _ => c := by
  apply positive_moment_unique m μ hm _ _ measurable_const measurable_const
  exact fun _ _ => rfl

theorem fair_signs_probability (σ : ℝ) : IsProbabilityMeasure (fairSigns σ) := by
  constructor
  norm_num [fairSigns, Measure.add_apply, Measure.smul_apply]
  exact ENNReal.inv_two_add_inv_two

attribute [local instance] fair_signs_probability

noncomputable def signPathMeasure (σ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => fairSigns σ)

theorem sign_path_probability (σ : ℝ) : IsProbabilityMeasure (signPathMeasure σ) := by
  unfold signPathMeasure
  infer_instance

attribute [local instance] sign_path_probability

theorem sign_path_law (σ : ℝ) (j : ℕ) :
    (signPathMeasure σ).map (fun ξ => ξ j) = fairSigns σ := by
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => fairSigns σ) j).map_eq

theorem sign_path_independent (σ : ℝ) :
    iIndepFun (fun j (ξ : ℕ → ℝ) => ξ j) (signPathMeasure σ) := by
  exact iIndepFun_infinitePi (fun _ => measurable_id)

theorem sign_path_positive_moment (m : MeasurableSpace (ℕ → ℝ))
    (hm : m ≤ MeasurableSpace.pi) (σ s : ℝ) (j : ℕ) :
    letI : MeasurableSpace (ℕ → ℝ) := MeasurableSpace.pi
    positiveConditionalMoment m (signPathMeasure σ)
      (fun ξ => ENNReal.ofReal (|ξ j| ^ s)) =ᵐ[signPathMeasure σ]
      fun _ => ENNReal.ofReal (|σ| ^ s) := by
  letI : MeasurableSpace (ℕ → ℝ) := MeasurableSpace.pi
  have hp : (fun ξ : ℕ → ℝ => ENNReal.ofReal (|ξ j| ^ s)) =ᵐ[signPathMeasure σ]
      fun _ => ENNReal.ofReal (|σ| ^ s) := by
    filter_upwards [fair_signs_support (signPathMeasure σ) (fun ξ => ξ j)
      (measurable_pi_apply j) σ (sign_path_law σ j)] with ξ hξ
    rcases hξ with hξ | hξ <;> simp [hξ]
  exact (positive_moment_congr m (signPathMeasure σ) hm _ _
    (((continuous_abs.measurable.comp (measurable_pi_apply j : Measurable (fun ξ : ℕ → ℝ => ξ j))).pow_const s).ennreal_ofReal)
    measurable_const hp).trans (positive_moment_const m (signPathMeasure σ) hm _)

theorem replacement_moment_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (w ξ : ℕ → Ω → ℝ) (hw : ∀ n, Measurable (w n)) (hξ : ∀ n, Measurable (ξ n))
    (s : ℝ) (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ n, Measurable[F n] (c n))
    (hc_eq : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w n ω| ^ s)) =ᵐ[μ] c n)
    (b : ℝ≥0∞)
    (hξ_bound : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|ξ n ω| ^ s)) ≤ᵐ[μ] fun _ => b)
    (M n : ℕ) (m : ℝ≥0∞) (hn : M ≤ n) :
    positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|replacementNoise w ξ c M m n ω| ^ s)) ≤ᵐ[μ]
      fun _ => max m b := by
  let S := replacementKeep c M m n
  have hS := replacement_keep_measurable F c hc M n m
  have hfun : (fun ω => ENNReal.ofReal (|replacementNoise w ξ c M m n ω| ^ s)) =
      S.piecewise (fun ω => ENNReal.ofReal (|w n ω| ^ s))
        (fun ω => ENNReal.ofReal (|ξ n ω| ^ s)) := by
    funext ω
    by_cases h : ω ∈ S <;> simp [replacementNoise, S, Set.piecewise, h]
  rw [hfun]
  filter_upwards [positive_moment_piecewise (F n) μ (F.le n) S hS _ _
    (((continuous_abs.measurable.comp (hw n)).pow_const s).ennreal_ofReal) (((continuous_abs.measurable.comp (hξ n)).pow_const s).ennreal_ofReal),
    hc_eq n, hξ_bound n] with ω hp he hb
  simp only [Function.comp_apply] at hp
  rw [hp]
  by_cases h : ω ∈ S
  · rw [Set.piecewise_eq_of_mem _ _ _ h, he]
    exact (h n hn le_rfl).trans (le_max_left _ _)
  · rw [Set.piecewise_eq_of_notMem _ _ _ h]
    exact hb.trans (le_max_right _ _)

theorem replacement_mean {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (w ξ : ℕ → Ω → ℝ) (hw : ∀ n, Integrable (w n) μ) (hξ : ∀ n, Integrable (ξ n) μ)
    (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ n, Measurable[F n] (c n))
    (hwm : ∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0)
    (hξm : ∀ n, μ[ξ n | F n] =ᵐ[μ] fun _ => 0) (M n : ℕ) (m : ℝ≥0∞) :
    μ[replacementNoise w ξ c M m n | F n] =ᵐ[μ] fun _ => 0 := by
  exact condExp_piecewise_same (F n) μ (F.le n) _
    (replacement_keep_measurable F c hc M n m) _ _ (hw n) (hξ n) 0 (hwm n) (hξm n)

theorem replacement_variance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (w ξ : ℕ → Ω → ℝ)
    (hw : ∀ n, Integrable (fun ω => w n ω ^ 2) μ)
    (hξ : ∀ n, Integrable (fun ω => ξ n ω ^ 2) μ)
    (c : ℕ → Ω → ℝ≥0∞) (hc : ∀ n, Measurable[F n] (c n)) (σ : ℝ)
    (hwm : ∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => σ ^ 2)
    (hξm : ∀ n, μ[(fun ω => ξ n ω ^ 2) | F n] =ᵐ[μ] fun _ => σ ^ 2)
    (M n : ℕ) (m : ℝ≥0∞) :
    μ[(fun ω => replacementNoise w ξ c M m n ω ^ 2) | F n] =ᵐ[μ] fun _ => σ ^ 2 := by
  have hfun : (fun ω => replacementNoise w ξ c M m n ω ^ 2) =
      (replacementKeep c M m n).piecewise (fun ω => w n ω ^ 2) (fun ω => ξ n ω ^ 2) := by
    funext ω
    by_cases h : ω ∈ replacementKeep c M m n <;> simp [replacementNoise, Set.piecewise, h]
  rw [hfun]
  exact condExp_piecewise_same (F n) μ (F.le n) _
    (replacement_keep_measurable F c hc M n m) _ _ (hw n) (hξ n) (σ ^ 2) (hwm n) (hξm n)

theorem product_sigma_mono {Ω Ξ : Type*} (m m' : MeasurableSpace Ω)
    (n n' : MeasurableSpace Ξ) (hm : m ≤ m') (hn : n ≤ n') : m.prod n ≤ m'.prod n' := by
  have hf : @Measurable (Ω × Ξ) Ω (m'.prod n') m Prod.fst :=
    measurable_fst.mono le_rfl hm
  have hg : @Measurable (Ω × Ξ) Ξ (m'.prod n') n Prod.snd :=
    measurable_snd.mono le_rfl hn
  simpa only [show (fun a : Ω × Ξ => (a.1, a.2)) = id from rfl,
    MeasurableSpace.comap_id] using (hf.prodMk hg).comap_le

noncomputable def productFiltration {Ω Ξ : Type*}
    [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    (F : Filtration ℕ mΩ) (G : Filtration ℕ mΞ) : Filtration ℕ (mΩ.prod mΞ) where
  seq j := (F j).prod (G j)
  mono' := fun _ _ h => product_sigma_mono _ _ _ _ (F.mono h) (G.mono h)
  le' := fun j => product_sigma_mono _ _ _ _ (F.le j) (G.le j)

noncomputable def signFiltration : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ)) :=
  fullReferenceFiltration (fun _ _ => 0) (fun j ξ => ξ j)
    (fun _ => measurable_const) (fun j => measurable_pi_apply j)

noncomputable def continuedNoise {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (s : ℝ) (M : ℕ) (m : ℝ≥0∞) (j : ℕ) : Ω × (ℕ → ℝ) → ℝ :=
  replacementNoise (fun n z => w n z.1) (fun n z => z.2 n)
    (fun n z => positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w n ω| ^ s)) z.1) M m j

theorem continued_noise_moments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (hw : ∀ n, Measurable (w n))
    (hi : ∀ n, Integrable (w n) μ) (hi₂ : ∀ n, Integrable (fun ω => w n ω ^ 2) μ)
    (σ s : ℝ) (hmean : ∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => σ ^ 2)
    (M : ℕ) (m : ℝ≥0∞) :
    let ρ := μ.prod (signPathMeasure σ)
    let H := productFiltration F signFiltration
    (∀ n, ρ[continuedNoise μ F w s M m n | H n] =ᵐ[ρ] fun _ => 0) ∧
    (∀ n, ρ[(fun z => continuedNoise μ F w s M m n z ^ 2) | H n] =ᵐ[ρ]
      fun _ => σ ^ 2) ∧
    (∀ n, M ≤ n → positiveConditionalMoment (H n) ρ
      (fun z => ENNReal.ofReal (|continuedNoise μ F w s M m n z| ^ s)) ≤ᵐ[ρ]
      fun _ => max m (ENNReal.ofReal (|σ| ^ s))) := by
  let ρ := μ.prod (signPathMeasure σ)
  let H := productFiltration F signFiltration
  let v : ℕ → Ω × (ℕ → ℝ) → ℝ := fun n z => w n z.1
  let ξ : ℕ → Ω × (ℕ → ℝ) → ℝ := fun n z => z.2 n
  let c : ℕ → Ω × (ℕ → ℝ) → ℝ≥0∞ := fun n z =>
    positiveConditionalMoment (F n) μ (fun ω => ENNReal.ofReal (|w n ω| ^ s)) z.1
  have hc (n : ℕ) : Measurable[H n] (c n) :=
    (positive_moment_measurable (F n) μ _).comp measurable_fst
  obtain ⟨hξi, hξi₂, _, hξmean, hξvar, _⟩ := fair_noise_conditions
    (signPathMeasure σ) (fun n ξ => ξ n) (fun n => measurable_pi_apply n)
    (sign_path_independent σ) σ (sign_path_law σ)
  have hvmean (n : ℕ) : ρ[v n | H n] =ᵐ[ρ] fun _ => 0 := by
    refine (condExp_prod_fst (F n) (signFiltration n) μ (signPathMeasure σ)
      (F.le n) (signFiltration.le n) (w n) (hi n)).trans ?_
    exact measurePreserving_fst.quasiMeasurePreserving.ae (hmean n)
  have hvvar (n : ℕ) : ρ[(fun z => v n z ^ 2) | H n] =ᵐ[ρ] fun _ => σ ^ 2 := by
    refine (condExp_prod_fst (F n) (signFiltration n) μ (signPathMeasure σ)
      (F.le n) (signFiltration.le n) _ (hi₂ n)).trans ?_
    exact measurePreserving_fst.quasiMeasurePreserving.ae (hvar n)
  have hξmean' (n : ℕ) : ρ[ξ n | H n] =ᵐ[ρ] fun _ => 0 := by
    refine (condExp_prod_snd (F n) (signFiltration n) μ (signPathMeasure σ)
      (F.le n) (signFiltration.le n) _ (hξi n)).trans ?_
    exact measurePreserving_snd.quasiMeasurePreserving.ae (hξmean n)
  have hξvar' (n : ℕ) : ρ[(fun z => ξ n z ^ 2) | H n] =ᵐ[ρ] fun _ => σ ^ 2 := by
    refine (condExp_prod_snd (F n) (signFiltration n) μ (signPathMeasure σ)
      (F.le n) (signFiltration.le n) _ (hξi₂ n)).trans ?_
    exact measurePreserving_snd.quasiMeasurePreserving.ae (hξvar n)
  have hξs (n : ℕ) : positiveConditionalMoment (H n) ρ
      (fun z => ENNReal.ofReal (|ξ n z| ^ s)) ≤ᵐ[ρ] fun _ => ENNReal.ofReal (|σ| ^ s) := by
    have he := positive_moment_prod_snd (F n) (signFiltration n) μ (signPathMeasure σ)
      (F.le n) (signFiltration.le n) _
      (((continuous_abs.measurable.comp
        (measurable_pi_apply n : Measurable (fun ξ : ℕ → ℝ => ξ n))).pow_const s).ennreal_ofReal)
    exact (he.trans (measurePreserving_snd.quasiMeasurePreserving.ae (sign_path_positive_moment (signFiltration n)
      (signFiltration.le n) σ s n))).le
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact replacement_mean ρ H v ξ (fun n => (hi n).comp_fst _)
      (fun n => (hξi n).comp_snd _) c hc hvmean hξmean' M n m
  · intro n
    exact replacement_variance ρ H v ξ (fun n => (hi₂ n).comp_fst _)
      (fun n => (hξi₂ n).comp_snd _) c hc σ hvvar hξvar' M n m
  · intro n hn
    exact replacement_moment_bound ρ H v ξ (fun n => (hw n).comp measurable_fst)
      (fun n => (measurable_pi_apply n).comp measurable_snd) s c hc
      (fun n => positive_moment_prod_fst (F n) (signFiltration n) μ (signPathMeasure σ)
        (F.le n) (signFiltration.le n) _
        (((continuous_abs.measurable.comp (hw n)).pow_const s).ennreal_ofReal))
      _ hξs M n m hn

theorem positive_moment_ofReal {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X : Ω → ℝ) (hX : Measurable X) (hi : Integrable X μ) (hpos : 0 ≤ᵐ[μ] X) :
    positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (X ω)) =ᵐ[μ]
      fun ω => ENNReal.ofReal ((μ[X | m]) ω) := by
  have hcpos : 0 ≤ᵐ[μ] μ[X | m] := condExp_nonneg hpos
  apply positive_moment_unique m μ hm _ _ hX.ennreal_ofReal
    (stronglyMeasurable_condExp.measurable.ennreal_ofReal)
  intro S hS
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae hcpos),
    setIntegral_condExp hm hi hS,
    ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_restrict_of_ae hpos)]

theorem positive_constant_to_condExp {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X : Ω → ℝ) (hX : Measurable X) (hi : Integrable X μ) (hpos : 0 ≤ᵐ[μ] X)
    (c : ℝ) (hc : 0 ≤ c)
    (he : positiveConditionalMoment m μ (fun ω => ENNReal.ofReal (X ω)) =ᵐ[μ]
      fun _ => ENNReal.ofReal c) : μ[X | m] =ᵐ[μ] fun _ => c := by
  filter_upwards [positive_moment_ofReal m μ hm X hX hi hpos, he, condExp_nonneg (m := m) hpos]
    with ω h1 h2 h3
  have h := congrArg ENNReal.toReal (h1.symm.trans h2)
  simpa only [ENNReal.toReal_ofReal h3, ENNReal.toReal_ofReal hc] using h

theorem continued_noise_source_conditions {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r w : ℕ → Ω → ℝ)
    (hr : ∀ n, Measurable (r n)) (hw : ∀ n, Measurable (w n)) (σ s : ℝ)
    (hmean : ∀ n, μ[w n | fullReferenceFiltration r w hr hw n] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ n, positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
      (fun ω => ENNReal.ofReal (w n ω ^ 2)) =ᵐ[μ] fun _ => ENNReal.ofReal (σ ^ 2))
    (M : ℕ) (m : ℝ≥0∞) :
    let F := fullReferenceFiltration r w hr hw
    let ρ := μ.prod (signPathMeasure σ)
    let H := productFiltration F signFiltration
    (∀ n, ρ[continuedNoise μ F w s M m n | H n] =ᵐ[ρ] fun _ => 0) ∧
    (∀ n, ρ[(fun z => continuedNoise μ F w s M m n z ^ 2) | H n] =ᵐ[ρ]
      fun _ => σ ^ 2) ∧
    (∀ n, M ≤ n → positiveConditionalMoment (H n) ρ
      (fun z => ENNReal.ofReal (|continuedNoise μ F w s M m n z| ^ s)) ≤ᵐ[ρ]
      fun _ => max m (ENNReal.ofReal (|σ| ^ s))) := by
  have hi (n : ℕ) := source_square_integrable μ r w hr hw n σ (hvar n)
  apply continued_noise_moments μ _ w hw (fun n => (hi n).1) (fun n => (hi n).2) σ s hmean
  intro n
  exact positive_constant_to_condExp _ μ (Filtration.le _ n) _ ((hw n).pow_const 2)
    (hi n).2 (Eventually.of_forall fun ω => sq_nonneg (w n ω)) _ (sq_nonneg σ) (hvar n)

theorem continued_noise_run_at_start {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (s : ℝ) (M : ℕ) (m : ℝ≥0∞) (z : Ω × (ℕ → ℝ))
    (p q : ℕ) (truth : Vec (p + (q + 1))) (s₀ : ClosedState p q) (r : ℕ → ℝ) :
    closedRun p q truth s₀ r (fun j => continuedNoise μ F w s M m j z) M =
      closedRun p q truth s₀ r (fun j => w j z.1) M := by
  apply closed_run_prefix
  · exact fun _ _ => rfl
  · intro j hj
    exact congrFun (replacement_before_start _ _ _ M j m hj) z

theorem continued_noise_coupling {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (s : ℝ) (M : ℕ) (m : ℝ≥0∞) (ω : Ω)
    (hD : ∀ j, positiveConditionalMoment (F j) μ
      (fun x => ENNReal.ofReal (|w j x| ^ s)) ω ≤ m)
    (ξ : ℕ → ℝ) (p q : ℕ) (truth : Vec (p + (q + 1))) (s₀ : ClosedState p q)
    (r : ℕ → ℝ) (n : ℕ) :
    closedRun p q truth s₀ r (fun j => continuedNoise μ F w s M m j (ω, ξ)) n =
      closedRun p q truth s₀ r (fun j => w j ω) n := by
  apply closed_run_prefix
  · exact fun _ _ => rfl
  · intro j _
    unfold continuedNoise replacementNoise
    apply Set.piecewise_eq_of_mem
    exact fun k _ _ => hD k

theorem continued_noise_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀ n, Measurable[F (n + 1)] (w n)) (s : ℝ) (M : ℕ) (m : ℝ≥0∞) (n : ℕ) :
    Measurable[productFiltration F signFiltration (n + 1)] (continuedNoise μ F w s M m n) := by
  let H := productFiltration F signFiltration
  let c : ℕ → Ω × (ℕ → ℝ) → ℝ≥0∞ := fun j z => positiveConditionalMoment (F j) μ
    (fun ω => ENNReal.ofReal (|w j ω| ^ s)) z.1
  have hc (j : ℕ) : Measurable[H j] (c j) :=
    (positive_moment_measurable (F j) μ _).comp measurable_fst
  have hS := replacement_keep_measurable H c hc M n m
  have hv : Measurable[H (n + 1)] (fun z : Ω × (ℕ → ℝ) => w n z.1) :=
    (hw n).comp measurable_fst
  have hs : Measurable[signFiltration (n + 1)] (fun ξ : ℕ → ℝ => ξ n) := by
    apply Measurable.of_comap_le
    exact le_sup_of_le_right (le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl)
  have hξ : Measurable[H (n + 1)] (fun z : Ω × (ℕ → ℝ) => z.2 n) :=
    hs.comp measurable_snd
  change Measurable[H (n + 1)] ((replacementKeep c M m n).piecewise
    (fun z : Ω × (ℕ → ℝ) => w n z.1) (fun z => z.2 n))
  exact hv.piecewise (H.mono (Nat.le_succ n) _ hS) hξ

theorem conditional_complement {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (C : Set Ω) (hC : MeasurableSet C) :
    μ[Cᶜ.indicator (fun _ => (1 : ℝ)) | m] =ᵐ[μ]
      fun ω => 1 - (μ[C.indicator (fun _ => (1 : ℝ)) | m]) ω := by
  have heq : Cᶜ.indicator (fun _ => (1 : ℝ)) =
      (fun _ => (1 : ℝ)) - C.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : ω ∈ C <;> simp [h]
  rw [heq]
  filter_upwards [condExp_sub (integrable_const (1 : ℝ)) ((integrable_const (1 : ℝ)).indicator hC) m]
    with ω hω
  simpa only [Pi.sub_apply, condExp_const hm] using hω

theorem conditional_disjoint_bound {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E C : Set Ω) (hE : MeasurableSet E) (hC : MeasurableSet C)
    (hdisjoint : Disjoint E C) :
    μ[E.indicator (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ]
      fun ω => 1 - (μ[C.indicator (fun _ => (1 : ℝ)) | m]) ω := by
  have hle : E.indicator (fun _ => (1 : ℝ)) ≤ Cᶜ.indicator (fun _ => (1 : ℝ)) := by
    intro ω
    by_cases h : ω ∈ E
    · have hc : ω ∉ C := fun hc => Set.disjoint_left.mp hdisjoint h hc
      simp [h, hc]
    · simp only [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  exact (condExp_mono ((integrable_const 1).indicator hE)
    ((integrable_const 1).indicator hC.compl) (Eventually.of_forall hle)).trans_eq
    (conditional_complement m μ hm C hC)

theorem continued_noise_failure_equivalence {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (w r : ℕ → Ω → ℝ)
    (s : ℝ) (M : ℕ) (m : ℝ≥0∞) (ω : Ω)
    (hD : ∀ j, positiveConditionalMoment (F j) μ
      (fun x => ENNReal.ofReal (|w j x| ^ s)) ω ≤ m)
    (ξ : ℕ → ℝ) (p q : ℕ) (truth : Vec (p + (q + 1))) (s₀ : ClosedState p q) :
    (ω, ξ) ∈ closedFailure p q truth s₀ (fun j z => r j z.1) (continuedNoise μ F w s M m) ↔
      ω ∈ closedFailure p q truth s₀ r w := by
  have heq : (fun j => continuedNoise μ F w s M m j (ω, ξ)) = fun j => w j ω := by
    funext j
    unfold continuedNoise replacementNoise
    apply Set.piecewise_eq_of_mem
    exact fun k _ _ => hD k
  unfold closedFailure
  change (¬ _) ↔ (¬ _)
  simp only [heq]

theorem continued_conditional_failure_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r w : ℕ → Ω → ℝ)
    (hr : ∀ n, Measurable (r n)) (hw : ∀ n, Measurable (w n))
    (σ s : ℝ) (M : ℕ) (m : ℝ≥0∞) (p q : ℕ)
    (truth : Vec (p + (q + 1))) (s₀ : ClosedState p q) :
    let F := fullReferenceFiltration r w hr hw
    let ρ := μ.prod (signPathMeasure σ)
    let H := productFiltration F signFiltration
    let D := {ω | ∀ j, positiveConditionalMoment (F j) μ
      (fun x => ENNReal.ofReal (|w j x| ^ s)) ω ≤ m}
    let C := (closedFailure p q truth s₀ (fun j z => r j z.1) (continuedNoise μ F w s M m))ᶜ
    (fun z => (μ[(closedFailure p q truth s₀ r w ∩ D).indicator (fun _ => (1 : ℝ)) |
      F M]) z.1) ≤ᵐ[ρ] fun z => 1 - (ρ[C.indicator (fun _ => (1 : ℝ)) | H M]) z := by
  let F := fullReferenceFiltration r w hr hw
  let ρ := μ.prod (signPathMeasure σ)
  let H := productFiltration F signFiltration
  let D := {ω | ∀ j, positiveConditionalMoment (F j) μ
    (fun x => ENNReal.ofReal (|w j x| ^ s)) ω ≤ m}
  let E := closedFailure p q truth s₀ r w ∩ D
  let C := (closedFailure p q truth s₀ (fun j z => r j z.1) (continuedNoise μ F w s M m))ᶜ
  have hDm : MeasurableSet D := by
    simp only [D, Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le
      ((positive_moment_measurable (F j) μ _).mono (F.le j) le_rfl) measurable_const
  have hEm : MeasurableSet E :=
    ((iSup_le fun j => F.le j) _
      (closed_failure_measurable p q truth s₀ r w hr hw)).inter hDm
  have hwm (n : ℕ) : Measurable (continuedNoise μ F w s M m n) :=
    (continued_noise_adapted μ F w (fun n =>
      full_reference_innovation_measurable r w hr hw n) s M m n).mono (H.le (n + 1)) le_rfl
  let J := fullReferenceFiltration (fun (j : ℕ) (z : Ω × (ℕ → ℝ)) => r j z.1)
    (continuedNoise μ F w s M m) (fun n => (hr n).comp measurable_fst) hwm
  have hJ : (⨆ j, J j) ≤ mΩ.prod MeasurableSpace.pi := iSup_le fun j => J.le j
  have hCm : MeasurableSet C :=
    (hJ _ (closed_failure_measurable p q truth s₀ _ _
      (fun n => (hr n).comp measurable_fst) hwm)).compl
  have hd : Disjoint (Prod.fst ⁻¹' E : Set (Ω × (ℕ → ℝ))) C := by
    apply Set.disjoint_left.mpr
    rintro ⟨ω, ξ⟩ ⟨hf, hD⟩ hc
    exact hc ((continued_noise_failure_equivalence μ F w r s M m ω hD ξ p q truth s₀).mpr hf)
  have hbound := conditional_disjoint_bound (H M) ρ (H.le M) _ C
    (hEm.preimage measurable_fst) hCm hd
  have hlift := condExp_prod_fst (F M) (signFiltration M) μ (signPathMeasure σ)
    (F.le M) (signFiltration.le M) (E.indicator (fun _ => (1 : ℝ)))
    ((integrable_const 1).indicator hEm)
  filter_upwards [hbound, hlift] with z hb hl
  exact hl.symm.trans_le hb

theorem continued_failure_half_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r w : ℕ → Ω → ℝ)
    (hr : ∀ n, Measurable (r n)) (hw : ∀ n, Measurable (w n))
    (σ s : ℝ) (M : ℕ) (m : ℝ≥0∞) (p q : ℕ)
    (truth : Vec (p + (q + 1))) (s₀ : ClosedState p q) (e : Ω × (ℕ → ℝ) → ℝ) :
    let F := fullReferenceFiltration r w hr hw
    let ρ := μ.prod (signPathMeasure σ)
    let H := productFiltration F signFiltration
    let D := {ω | ∀ j, positiveConditionalMoment (F j) μ
      (fun x => ENNReal.ofReal (|w j x| ^ s)) ω ≤ m}
    let C := (closedFailure p q truth s₀ (fun j z => r j z.1) (continuedNoise μ F w s M m))ᶜ
    (∀ᵐ z ∂ρ, 1 / 2 - e z ≤ (ρ[C.indicator (fun _ => (1 : ℝ)) | H M]) z) →
    (∀ᵐ z ∂ρ, (μ[(closedFailure p q truth s₀ r w ∩ D).indicator (fun _ => (1 : ℝ)) |
      F M]) z.1 ≤ 1 / 2 + e z) := by
  dsimp only
  intro hsuccess
  filter_upwards [continued_conditional_failure_bound μ r w hr hw σ s M m p q truth s₀,
    hsuccess] with z hb hs
  linarith

end Paper002
