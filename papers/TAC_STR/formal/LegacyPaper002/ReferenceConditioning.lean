import LegacyPaper002.ReferenceFiltration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

set_option autoImplicit false

namespace Paper002

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory

abbrev ReferenceNoisePath := (ℕ → ℝ) × (ℕ → ℝ)

noncomputable def referenceNoisePath {Ω : Type*} (r w : ℕ → Ω → ℝ)
    (ω : Ω) : ReferenceNoisePath := (fun j => r j ω, fun j => w j ω)

theorem reference_noise_path_measurable {Ω : Type*} [MeasurableSpace Ω]
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j)) :
    Measurable (referenceNoisePath r w) :=
  (measurable_pi_lambda _ hr).prodMk (measurable_pi_lambda _ hw)

theorem canonical_filtration_comap {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j))
    (n : ℕ) :
    fullReferenceFiltration r w hr hw n =
      MeasurableSpace.comap (referenceNoisePath r w)
        (fullReferenceFiltration (fun j (x : ReferenceNoisePath) => x.1 j)
          (fun j x => x.2 j) (fun j => (measurable_pi_apply j).comp measurable_fst)
          (fun j => (measurable_pi_apply j).comp measurable_snd) n) := by
  simp only [fullReferenceFiltration, MeasurableSpace.comap_sup,
    MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

theorem disintegrate_measurable_ae {Ω β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace β]
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Ω → β) (hR : Measurable R)
    (P : Ω → Prop) (hP : MeasurableSet {ω | P ω}) (h : ∀ᵐ ω ∂μ, P ω) :
    ∀ᵐ r ∂μ.map R, ∀ᵐ ω ∂condDistrib id R μ r, P ω := by
  have hm : Measurable (fun ω => (R ω, ω)) := hR.prodMk measurable_id
  have hp : MeasurableSet {x : β × Ω | P x.2} := hP.preimage measurable_snd
  have hj : ∀ᵐ x ∂μ.map (fun ω => (R ω, ω)), P x.2 :=
    (ae_map_iff hm.aemeasurable hp).mpr h
  have hprod : μ.map R ⊗ₘ condDistrib id R μ = μ.map (fun ω => (R ω, ω)) := by
    simpa only [id_eq] using compProd_map_condDistrib (μ := μ) (X := R) aemeasurable_id
  rw [← hprod] at hj
  exact Measure.ae_ae_of_ae_compProd hj

theorem conditioned_reference_constant (μ : Measure ReferenceNoisePath) [IsFiniteMeasure μ] :
    ∀ᵐ r ∂μ.map Prod.fst,
      (fun x : ReferenceNoisePath => x.1) =ᵐ[condDistrib id Prod.fst μ r] fun _ => r := by
  have hm : Measurable (fun x : ReferenceNoisePath => (x.1, x)) :=
    measurable_fst.prodMk measurable_id
  have hp : MeasurableSet {x : (ℕ → ℝ) × ReferenceNoisePath | x.2.1 = x.1} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_fst
  have hj : ∀ᵐ x ∂μ.map (fun x : ReferenceNoisePath => (x.1, x)), x.2.1 = x.1 :=
    (ae_map_iff hm.aemeasurable hp).mpr (ae_of_all _ fun _ => rfl)
  have hprod : μ.map Prod.fst ⊗ₘ condDistrib id Prod.fst μ =
      μ.map (fun x : ReferenceNoisePath => (x.1, x)) := by
    simpa only [id_eq] using compProd_map_condDistrib (μ := μ) (X := Prod.fst) aemeasurable_id
  rw [← hprod] at hj
  exact Measure.ae_ae_of_ae_compProd hj

theorem conditioned_reference_independent (μ : Measure ReferenceNoisePath) [IsFiniteMeasure μ] :
    ∀ᵐ r ∂μ.map Prod.fst,
      IndepFun (fun x : ReferenceNoisePath => x.1) (fun x => x.2)
        (condDistrib id Prod.fst μ r) := by
  filter_upwards [conditioned_reference_constant μ] with r hr
  exact (indepFun_const_left r (fun x : ReferenceNoisePath => x.2)).congr hr.symm (by rfl)

theorem conditioned_integral_identity {Ω β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace β]
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Ω → β) (hR : Measurable R)
    (f : Ω → ℝ) (hf : Measurable f) (hint : Integrable f μ)
    (g : β → ℝ) (hg : Measurable g)
    (heq : μ[f | MeasurableSpace.comap R inferInstance] =ᵐ[μ] fun ω => g (R ω)) :
    ∀ᵐ r ∂μ.map R, ∫ ω, f ω ∂condDistrib id R μ r = g r := by
  have hk : Measurable (fun r => ∫ ω, f ω ∂condDistrib id R μ r) :=
    ((hf.stronglyMeasurable.comp_measurable measurable_snd).integral_condDistrib).measurable
  apply (ae_map_iff hR.aemeasurable (measurableSet_eq_fun hk hg)).mpr
  exact (condExp_ae_eq_integral_condDistrib_id hR hint).symm.trans heq

theorem conditional_indicator_zero {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (f : Ω → ℝ) (hint : Integrable f μ) (s : Set Ω)
    (hs : MeasurableSet[m] s) (hzero : μ[f | m] =ᵐ[μ] (0 : Ω → ℝ)) :
    μ[s.indicator f | m] =ᵐ[μ] (0 : Ω → ℝ) := by
  filter_upwards [condExp_indicator hint hs, hzero] with ω hi hz
  rw [hi]
  by_cases h : ω ∈ s <;> simp [Set.indicator, h, hz]

theorem conditioned_past_tests_zero {Ω β ι : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace β] [Countable ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (R : Ω → β) (hR : Measurable R)
    (m : ι → MeasurableSpace Ω) (hm : ∀ i, m i ≤ ‹MeasurableSpace Ω›)
    (hbase : ∀ i, MeasurableSpace.comap R inferInstance ≤ m i)
    (f : ι → Ω → ℝ) (hf : ∀ i, Measurable (f i)) (hint : ∀ i, Integrable (f i) μ)
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet[m i] (s i))
    (hzero : ∀ i, μ[f i | m i] =ᵐ[μ] (0 : Ω → ℝ)) :
    ∀ᵐ r ∂μ.map R, ∀ i, ∫ ω, (s i).indicator (f i) ω ∂condDistrib id R μ r = 0 := by
  apply ae_all_iff.mpr
  intro i
  have hz := conditional_indicator_zero (m i) μ (hm i) (f i) (hint i) (s i) (hs i) (hzero i)
  have ht := condExp_condExp_of_le (f := (s i).indicator (f i)) (hbase i) (hm i) (μ := μ)
  have heq : μ[(s i).indicator (f i) | MeasurableSpace.comap R inferInstance] =ᵐ[μ] (0 : Ω → ℝ) :=
    ht.symm.trans ((condExp_congr_ae hz).trans (EventuallyEq.of_eq condExp_zero))
  exact conditioned_integral_identity μ R hR _ ((hf i).indicator (hm i _ (hs i)))
    ((hint i).indicator (hm i _ (hs i))) (fun _ => 0) measurable_const heq

theorem positive_moment_cutoff_integral_finite {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (X : Ω → ℝ≥0∞) (hX : Measurable X) (K : ℝ) :
    ∫⁻ ω in {ω | positiveConditionalMoment m μ X ω ≤ ENNReal.ofReal K}, X ω ∂μ < ⊤ := by
  let s := {ω | positiveConditionalMoment m μ X ω ≤ ENNReal.ofReal K}
  have hs : MeasurableSet[m] s := measurableSet_le (positive_moment_measurable m μ X) measurable_const
  rw [← positive_moment_set_integral m μ hm X hX s hs]
  have hb : ∫⁻ ω in s, positiveConditionalMoment m μ X ω ∂μ ≤
      ∫⁻ ω in s, ENNReal.ofReal K ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (hm _ hs)] with ω hω
    exact hω
  apply lt_of_le_of_lt hb
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (μ.restrict s) Set.univ)

theorem nested_conditional_law {R S T : Type*} [MeasurableSpace R]
    [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace.CountablyGenerated S]
    [StandardBorelSpace T] [Nonempty T]
    (μ : Measure R) [IsFiniteMeasure μ] (κ : Kernel R (S × T)) [IsMarkovKernel κ] :
    let ρ := (μ ⊗ₘ κ).map MeasurableEquiv.prodAssoc.symm
    ∀ᵐ r ∂μ, ∀ᵐ s ∂κ.fst r, ρ.condKernel (r, s) = (κ r).condKernel s := by
  let ρ := (μ ⊗ₘ κ).map MeasurableEquiv.prodAssoc.symm
  have hρ : ρ = (μ ⊗ₘ κ.fst) ⊗ₘ κ.condKernel := by
    dsimp [ρ]
    simpa only [κ.disintegrate κ.condKernel] using
      (Measure.compProd_assoc (μ := μ) (κ := κ.fst) (η := κ.condKernel))
  have heq : ρ.condKernel =ᵐ[μ ⊗ₘ κ.fst] κ.condKernel := by
    simpa only [hρ] using condKernel_compProd (μ ⊗ₘ κ.fst) κ.condKernel
  filter_upwards [Measure.ae_ae_of_ae_compProd heq] with r hr
  filter_upwards [hr, Kernel.condKernel_apply_eq_condKernel κ r] with s hs hslice
  exact hs.trans hslice

theorem nested_real_moments {R S : Type*} [MeasurableSpace R]
    [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    (μ : Measure R) [IsFiniteMeasure μ] (κ : Kernel R (S × ℝ)) [IsMarkovKernel κ] :
    let ρ := (μ ⊗ₘ κ).map MeasurableEquiv.prodAssoc.symm
    ∀ᵐ r ∂μ, ∀ᵐ s ∂κ.fst r,
      (∫ x, x ∂ρ.condKernel (r, s)) = ∫ x, x ∂(κ r).condKernel s ∧
      (∀ ν : ℝ, (∫⁻ x, ENNReal.ofReal (|x| ^ ν) ∂ρ.condKernel (r, s)) =
        ∫⁻ x, ENNReal.ofReal (|x| ^ ν) ∂(κ r).condKernel s) := by
  filter_upwards [nested_conditional_law μ κ] with r hr
  filter_upwards [hr] with s hs
  rw [hs]
  exact ⟨rfl, fun _ => rfl⟩

theorem nested_joint_law {Ω R S T : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace S] [MeasurableSpace T] [StandardBorelSpace S] [Nonempty S]
    [StandardBorelSpace T] [Nonempty T]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r : Ω → R) (s : Ω → S) (t : Ω → T)
    (hr : Measurable r) (hs : Measurable s) (ht : Measurable t) :
    ((μ.map r) ⊗ₘ condDistrib (fun ω => (s ω, t ω)) r μ).map
      MeasurableEquiv.prodAssoc.symm = μ.map (fun ω => ((r ω, s ω), t ω)) := by
  rw [compProd_map_condDistrib (hs.prodMk ht).aemeasurable,
    Measure.map_map (by fun_prop) (hr.prodMk (hs.prodMk ht))]
  rfl

theorem positive_moment_cutoff_integrable {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (f : Ω → ℝ) (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (K : ℝ) :
    IntegrableOn f {ω | positiveConditionalMoment m μ (fun x => ENNReal.ofReal (f x)) ω ≤
      ENNReal.ofReal K} μ := by
  constructor
  · exact hf.aestronglyMeasurable.restrict
  · apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).mpr
    exact positive_moment_cutoff_integral_finite m μ hm _ hf.ennreal_ofReal K

theorem conditional_law_after_reference {Ω R S T : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace R]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace.CountablyGenerated S] [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r : Ω → R) (s : Ω → S) (t : Ω → T)
    (hr : Measurable r) (hs : Measurable s) (ht : Measurable t) :
    ∀ᵐ a ∂μ.map r, ∀ᵐ ω ∂condDistrib id r μ a,
      condDistrib t (fun x => (r x, s x)) μ (a, s ω) =
        condDistrib t s (condDistrib id r μ a) (s ω) := by
  let κ := condDistrib (fun x => (s x, t x)) r μ
  have hjoint := nested_joint_law μ r s t hr hs ht
  have hkernel : ((μ.map r ⊗ₘ κ).map MeasurableEquiv.prodAssoc.symm).condKernel =
      condDistrib t (fun x => (r x, s x)) μ := by
    rw [condDistrib]
    congr 1
  have hn : ∀ᵐ a ∂μ.map r, ∀ᵐ b ∂κ.fst a,
      condDistrib t (fun x => (r x, s x)) μ (a, b) = (κ a).condKernel b := by
    simpa only [hkernel] using nested_conditional_law (μ.map r) κ
  have hmap := condDistrib_comp (μ := μ) (mβ := inferInstance) r (aemeasurable_id (μ := μ)) (hs.prodMk ht)
  filter_upwards [hn, hmap] with a ha hma
  have hκ : κ a = (condDistrib id r μ a).map (fun x => (s x, t x)) := by
    simpa only [Function.comp_id, Kernel.map_apply _ (hs.prodMk ht)] using hma
  have hfst : κ.fst a = (condDistrib id r μ a).map s := by
    change (κ a).fst = _
    rw [hκ, Measure.fst_map_prodMk ht]
  have hslice : (κ a).condKernel = condDistrib t s (condDistrib id r μ a) := by
    rw [condDistrib]
    congr 1
  have htest : ∀ᵐ b ∂(condDistrib id r μ a).map s,
      condDistrib t (fun x => (r x, s x)) μ (a, b) = (κ a).condKernel b := by
    simpa only [hfst] using ha
  filter_upwards [ae_of_ae_map hs.aemeasurable htest] with ω hω
  exact hω.trans (congrArg (fun K : Kernel S T => K (s ω)) hslice)

theorem conditional_noise_laws_all_times {Ω R S : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace R]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace.CountablyGenerated S]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r : Ω → R) (hr : Measurable r)
    (past : ℕ → Ω → S) (w : ℕ → Ω → ℝ)
    (hp : ∀ n, Measurable (past n)) (hw : ∀ n, Measurable (w n)) :
    ∀ᵐ a ∂μ.map r, ∀ n, ∀ᵐ ω ∂condDistrib id r μ a,
      condDistrib (w n) (fun x => (r x, past n x)) μ (a, past n ω) =
        condDistrib (w n) (past n) (condDistrib id r μ a) (past n ω) := by
  exact ae_all_iff.mpr fun n => conditional_law_after_reference μ r (past n) (w n) hr (hp n) (hw n)

noncomputable def pastNoise (n : ℕ) (x : ReferenceNoisePath) : ℕ → ℝ :=
  fun j => if j < n then x.2 j else 0

noncomputable def referencePast (n : ℕ) (x : ReferenceNoisePath) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (x.1, pastNoise n x)

noncomputable def canonicalFiltration : Filtration ℕ (inferInstance : MeasurableSpace ReferenceNoisePath) :=
  fullReferenceFiltration (fun j x => x.1 j) (fun j x => x.2 j)
    (fun j => (measurable_pi_apply j).comp measurable_fst)
    (fun j => (measurable_pi_apply j).comp measurable_snd)

theorem past_noise_measurable (n : ℕ) : Measurable (pastNoise n) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j < n
  · simpa only [pastNoise, if_pos h] using (measurable_pi_apply j).comp measurable_snd
  · simpa only [pastNoise, if_neg h] using (measurable_const : Measurable (fun _ : ReferenceNoisePath => (0 : ℝ)))

theorem canonical_filtration_generated (n : ℕ) :
    canonicalFiltration n = MeasurableSpace.comap (referencePast n) inferInstance := by
  let Z := referencePast n
  have hZ : Measurable[MeasurableSpace.comap Z inferInstance] Z := Measurable.of_comap_le le_rfl
  apply le_antisymm
  · change (⨆ j, MeasurableSpace.comap (fun x : ReferenceNoisePath => x.1 j) (borel ℝ)) ⊔
        (⨆ j, ⨆ (_ : j < n), MeasurableSpace.comap (fun x : ReferenceNoisePath => x.2 j) (borel ℝ)) ≤ _
    apply sup_le
    · refine iSup_le fun j => ?_
      exact (((measurable_pi_apply j).comp measurable_fst).comp hZ).comap_le
    · refine iSup₂_le fun j hj => ?_
      have hm := (((measurable_pi_apply j).comp measurable_snd).comp hZ)
      have he : Measurable[MeasurableSpace.comap Z inferInstance] (fun x : ReferenceNoisePath => x.2 j) := by
        change Measurable[MeasurableSpace.comap Z inferInstance] (fun x => (Z x).2 j) at hm
        simpa only [Z, referencePast, pastNoise, if_pos hj] using hm
      exact he.comap_le
  · have hR : Measurable[canonicalFiltration n] (fun x : ReferenceNoisePath => x.1) := by
      refine @measurable_pi_lambda ReferenceNoisePath ℕ (fun _ => ℝ)
        (canonicalFiltration n) (fun _ => inferInstance) _ ?_
      intro j
      exact full_reference_measurable (fun j (x : ReferenceNoisePath) => x.1 j) (fun j x => x.2 j)
        (fun j => (measurable_pi_apply j).comp measurable_fst)
        (fun j => (measurable_pi_apply j).comp measurable_snd) j n
    have hPast : Measurable[canonicalFiltration n] (pastNoise n) := by
      refine @measurable_pi_lambda ReferenceNoisePath ℕ (fun _ => ℝ)
        (canonicalFiltration n) (fun _ => inferInstance) _ ?_
      intro j
      by_cases h : j < n
      · have hm : Measurable[canonicalFiltration n] (fun x : ReferenceNoisePath => x.2 j) := by
          apply Measurable.of_comap_le
          exact le_sup_of_le_right (le_iSup₂_of_le j h le_rfl)
        simpa only [pastNoise, if_pos h] using hm
      · simpa only [pastNoise, if_neg h] using
          (measurable_const : Measurable[canonicalFiltration n] (fun _ : ReferenceNoisePath => (0 : ℝ)))
    exact (hR.prodMk hPast).comap_le

theorem original_filtration_generated {Ω : Type*} [MeasurableSpace Ω]
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j))
    (n : ℕ) : fullReferenceFiltration r w hr hw n =
      MeasurableSpace.comap (fun ω => referencePast n (referenceNoisePath r w ω)) inferInstance := by
  rw [canonical_filtration_comap r w hr hw n]
  change MeasurableSpace.comap (referenceNoisePath r w) (canonicalFiltration n) = _
  rw [canonical_filtration_generated, MeasurableSpace.comap_comp]
  rfl

theorem full_reference_conditioning_law (μ : Measure ReferenceNoisePath) [IsFiniteMeasure μ] :
    ∀ᵐ r ∂μ.map Prod.fst, ∀ n, ∀ᵐ x ∂condDistrib id Prod.fst μ r,
      condDistrib (fun y : ReferenceNoisePath => y.2 n) (referencePast n) μ (referencePast n x) =
        condDistrib (fun y : ReferenceNoisePath => y.2 n) (pastNoise n)
          (condDistrib id Prod.fst μ r) (pastNoise n x) := by
  have hnoise := conditional_noise_laws_all_times μ Prod.fst measurable_fst pastNoise
    (fun n (x : ReferenceNoisePath) => x.2 n) past_noise_measurable
    (fun n => (measurable_pi_apply n).comp measurable_snd)
  filter_upwards [hnoise, conditioned_reference_constant μ] with r hr hc
  intro n
  filter_upwards [hr n, hc] with x hx hxr
  change condDistrib (fun y : ReferenceNoisePath => y.2 n) (referencePast n) μ
    (x.1, pastNoise n x) = _
  rw [hxr]
  exact hx

theorem full_reference_moments_preserved (μ : Measure ReferenceNoisePath) [IsFiniteMeasure μ] :
    ∀ᵐ r ∂μ.map Prod.fst, ∀ n, ∀ᵐ x ∂condDistrib id Prod.fst μ r,
      let L := condDistrib (fun y : ReferenceNoisePath => y.2 n) (referencePast n) μ (referencePast n x)
      let Lr := condDistrib (fun y : ReferenceNoisePath => y.2 n) (pastNoise n)
        (condDistrib id Prod.fst μ r) (pastNoise n x)
      (∫ z, z ∂L) = (∫ z, z ∂Lr) ∧
        (∀ ν : ℝ, (∫⁻ z, ENNReal.ofReal (|z| ^ ν) ∂L) =
          ∫⁻ z, ENNReal.ofReal (|z| ^ ν) ∂Lr) := by
  filter_upwards [full_reference_conditioning_law μ] with r hr
  intro n
  filter_upwards [hr n] with x hx
  simp [hx]

noncomputable def fullNoiseLaw (μ : Measure ReferenceNoisePath) [IsFiniteMeasure μ]
    (n : ℕ) (x : ReferenceNoisePath) : Measure ℝ :=
  condDistrib (fun y : ReferenceNoisePath => y.2 n) (referencePast n) μ (referencePast n x)

noncomputable def pastNoiseLaw (μ : Measure ReferenceNoisePath) [IsFiniteMeasure μ]
    (n : ℕ) (x : ReferenceNoisePath) : Measure ℝ :=
  condDistrib (fun y : ReferenceNoisePath => y.2 n) (pastNoise n) μ (pastNoise n x)

theorem full_noise_mean_measurable (μ : Measure ReferenceNoisePath) [IsFiniteMeasure μ] (n : ℕ) :
    Measurable (fun x => ∫ z, z ∂fullNoiseLaw μ n x) := by
  have hk : Measurable (fun a : ReferenceNoisePath => ∫ z : ℝ, z ∂condDistrib
      (fun y : ReferenceNoisePath => y.2 n) (referencePast n) μ a) :=
    ((show StronglyMeasurable (fun p : ReferenceNoisePath × ℝ => p.2) from
      measurable_snd.stronglyMeasurable).integral_condDistrib).measurable
  exact hk.comp (measurable_fst.prodMk (past_noise_measurable n))

theorem full_noise_moment_measurable (μ : Measure ReferenceNoisePath) [IsFiniteMeasure μ]
    (n : ℕ) (ν : ℝ) : Measurable (fun x => ∫⁻ z, ENNReal.ofReal (|z| ^ ν) ∂fullNoiseLaw μ n x) := by
  have hf : Measurable (fun z : ℝ => ENNReal.ofReal (|z| ^ ν)) :=
    (continuous_abs.measurable.pow_const ν).ennreal_ofReal
  have hk : Measurable (fun a : ReferenceNoisePath => ∫⁻ z, ENNReal.ofReal (|z| ^ ν) ∂condDistrib
      (fun y : ReferenceNoisePath => y.2 n) (referencePast n) μ a) := hf.lintegral_kernel
  exact hk.comp (measurable_fst.prodMk (past_noise_measurable n))

theorem full_noise_event_measurable (μ : Measure ReferenceNoisePath) [IsFiniteMeasure μ]
    (σ ν : ℝ) : MeasurableSet {x : ReferenceNoisePath | ∃ K : ℕ, ∀ n,
    (∫ z, z ∂fullNoiseLaw μ n x) = 0 ∧
    (∫⁻ z, ENNReal.ofReal (|z| ^ (2 : ℝ)) ∂fullNoiseLaw μ n x) = ENNReal.ofReal (σ ^ 2) ∧
    (∫⁻ z, ENNReal.ofReal (|z| ^ ν) ∂fullNoiseLaw μ n x) ≤ ENNReal.ofReal K} := by
  let P : ReferenceNoisePath → Prop := fun x => ∃ K : ℕ, ∀ n,
    (∫ z, z ∂fullNoiseLaw μ n x) = 0 ∧
    (∫⁻ z, ENNReal.ofReal (|z| ^ (2 : ℝ)) ∂fullNoiseLaw μ n x) = ENNReal.ofReal (σ ^ 2) ∧
    (∫⁻ z, ENNReal.ofReal (|z| ^ ν) ∂fullNoiseLaw μ n x) ≤ ENNReal.ofReal K
  have hPmeas : MeasurableSet {x | P x} := by
    have heq : {x | P x} = ⋃ K : ℕ, ⋂ n : ℕ, {x |
        (∫ z, z ∂fullNoiseLaw μ n x) = 0 ∧
        (∫⁻ z, ENNReal.ofReal (|z| ^ (2 : ℝ)) ∂fullNoiseLaw μ n x) = ENNReal.ofReal (σ ^ 2) ∧
        (∫⁻ z, ENNReal.ofReal (|z| ^ ν) ∂fullNoiseLaw μ n x) ≤ ENNReal.ofReal K} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, P]
    rw [heq]
    apply MeasurableSet.iUnion
    intro K
    apply MeasurableSet.iInter
    intro n
    exact (measurableSet_eq_fun (full_noise_mean_measurable μ n) measurable_const).inter
      (((full_noise_moment_measurable μ n 2) (measurableSet_singleton (ENNReal.ofReal (σ ^ 2)))).inter
        (measurableSet_le (full_noise_moment_measurable μ n ν) measurable_const))
  exact hPmeas

theorem reference_noise_conditions_preserved (μ : Measure ReferenceNoisePath) [IsFiniteMeasure μ]
    (σ ν : ℝ)
    (hnoise : ∀ᵐ x ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      (∫ z, z ∂fullNoiseLaw μ n x) = 0 ∧
      (∫⁻ z, ENNReal.ofReal (|z| ^ (2 : ℝ)) ∂fullNoiseLaw μ n x) = ENNReal.ofReal (σ ^ 2) ∧
      (∫⁻ z, ENNReal.ofReal (|z| ^ ν) ∂fullNoiseLaw μ n x) ≤ ENNReal.ofReal K) :
    ∀ᵐ r ∂μ.map Prod.fst, ∀ᵐ x ∂condDistrib id Prod.fst μ r,
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
        (∫ z, z ∂pastNoiseLaw (condDistrib id Prod.fst μ r) n x) = 0 ∧
        (∫⁻ z, ENNReal.ofReal (|z| ^ (2 : ℝ)) ∂pastNoiseLaw (condDistrib id Prod.fst μ r) n x) = ENNReal.ofReal (σ ^ 2) ∧
        (∫⁻ z, ENNReal.ofReal (|z| ^ ν) ∂pastNoiseLaw (condDistrib id Prod.fst μ r) n x) ≤ ENNReal.ofReal K := by
  let P : ReferenceNoisePath → Prop := fun x => ∃ K : ℕ, ∀ n,
    (∫ z, z ∂fullNoiseLaw μ n x) = 0 ∧
    (∫⁻ z, ENNReal.ofReal (|z| ^ (2 : ℝ)) ∂fullNoiseLaw μ n x) = ENNReal.ofReal (σ ^ 2) ∧
    (∫⁻ z, ENNReal.ofReal (|z| ^ ν) ∂fullNoiseLaw μ n x) ≤ ENNReal.ofReal K
  have hPmeas : MeasurableSet {x | P x} := full_noise_event_measurable μ σ ν
  have hP : ∀ᵐ x ∂μ, P x := by
    filter_upwards [hnoise] with x hx
    obtain ⟨K, _, hK⟩ := hx
    obtain ⟨M, hM⟩ := exists_nat_ge K
    exact ⟨M, fun n => ⟨(hK n).1, (hK n).2.1,
      (hK n).2.2.trans (ENNReal.ofReal_le_ofReal hM)⟩⟩
  have hc := disintegrate_measurable_ae μ Prod.fst measurable_fst P hPmeas hP
  filter_upwards [hc, full_reference_conditioning_law μ] with r hr hlaw
  have hall := ae_all_iff.mpr hlaw
  filter_upwards [hr, hall] with x hx heq
  obtain ⟨M, hM⟩ := hx
  refine ⟨M, by positivity, ?_⟩
  intro n
  simpa only [pastNoiseLaw, ← heq n, fullNoiseLaw] using hM n

theorem bounded_reference_marginal (μ : Measure ReferenceNoisePath)
    (hbound : ∀ᵐ x ∂μ, ∃ K : ℝ, ∀ j, |x.1 j| ≤ K) :
    ∀ᵐ r ∂μ.map Prod.fst, ∃ K : ℕ, ∀ j, |r j| ≤ (K : ℝ) := by
  have hmeas : MeasurableSet {r : ℕ → ℝ | ∃ K : ℕ, ∀ j, |r j| ≤ (K : ℝ)} := by
    have heq : {r : ℕ → ℝ | ∃ K : ℕ, ∀ j, |r j| ≤ (K : ℝ)} =
        ⋃ K : ℕ, ⋂ j : ℕ, {r : ℕ → ℝ | |r j| ≤ (K : ℝ)} := by ext r; simp
    rw [heq]
    exact MeasurableSet.iUnion fun K => MeasurableSet.iInter fun j =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply j)) measurable_const
  apply (ae_map_iff measurable_fst.aemeasurable hmeas).mpr
  filter_upwards [hbound] with x hx
  obtain ⟨K, hK⟩ := hx
  obtain ⟨M, hM⟩ := exists_nat_ge K
  exact ⟨M, fun j => (hK j).trans hM⟩

theorem reassemble_reference_ae {Ω R : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace R]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r : Ω → R) (hr : Measurable r)
    (P : Ω → Prop) (hP : MeasurableSet {ω | P ω})
    (h : ∀ᵐ a ∂μ.map r, ∀ᵐ ω ∂condDistrib id r μ a, P ω) :
    ∀ᵐ ω ∂μ, P ω := by
  have hj : ∀ᵐ x ∂μ.map r ⊗ₘ condDistrib id r μ, P x.2 :=
    Measure.ae_compProd_of_ae_ae (hP.preimage measurable_snd) h
  rw [compProd_map_condDistrib (μ := μ) (X := r) aemeasurable_id] at hj
  exact ae_of_ae_map (hr.prodMk measurable_id).aemeasurable hj

theorem conditional_law_set_integral {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r : Ω → R) (w : Ω → ℝ)
    (hr : Measurable r) (hw : Measurable w) (ψ : ℝ → ℝ≥0∞) (hψ : Measurable ψ)
    (s : Set Ω) (hs : MeasurableSet[MeasurableSpace.comap r inferInstance] s) :
    (∫⁻ ω in s, ∫⁻ z, ψ z ∂condDistrib w r μ (r ω) ∂μ) = ∫⁻ ω in s, ψ (w ω) ∂μ := by
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  let κ := condDistrib w r μ
  let f : R × ℝ → ℝ≥0∞ := (Prod.fst ⁻¹' t).indicator (fun p => ψ p.2)
  have hf : Measurable f := (hψ.comp measurable_snd).indicator (ht.preimage measurable_fst)
  have hk : Measurable (fun a => ∫⁻ z, ψ z ∂κ a) := hψ.lintegral_kernel
  have hprod := Measure.lintegral_compProd (μ := μ.map r) (κ := κ) hf
  rw [compProd_map_condDistrib hw.aemeasurable,
    lintegral_map hf (hr.prodMk hw)] at hprod
  have hinner : (fun a => ∫⁻ z, f (a, z) ∂κ a) = t.indicator (fun a => ∫⁻ z, ψ z ∂κ a) := by
    funext a
    by_cases h : a ∈ t <;> simp [f, Set.indicator, h]
  rw [hinner, lintegral_map (hk.indicator ht) hr] at hprod
  change (∫⁻ ω, (r ⁻¹' t).indicator (fun ω => ψ (w ω)) ω ∂μ) =
    (∫⁻ ω, (r ⁻¹' t).indicator (fun ω => ∫⁻ z, ψ z ∂κ (r ω)) ω ∂μ) at hprod
  rw [lintegral_indicator (hr ht), lintegral_indicator (hr ht)] at hprod
  exact hprod.symm

theorem positive_moment_equals_conditional_law {Ω R : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace R] (μ : Measure Ω) [IsFiniteMeasure μ] (r : Ω → R) (w : Ω → ℝ)
    (hr : Measurable r) (hw : Measurable w) (ψ : ℝ → ℝ≥0∞) (hψ : Measurable ψ) :
    positiveConditionalMoment (MeasurableSpace.comap r inferInstance) μ (fun ω => ψ (w ω)) =ᵐ[μ]
      fun ω => ∫⁻ z, ψ z ∂condDistrib w r μ (r ω) := by
  let m := MeasurableSpace.comap r inferInstance
  letI : MeasurableSpace Ω := mΩ
  have hm : m ≤ mΩ := hr.comap_le
  have hOld := positive_moment_measurable m μ (fun ω => ψ (w ω))
  have hK : Measurable (fun a => ∫⁻ z, ψ z ∂condDistrib w r μ a) := hψ.lintegral_kernel
  have hNew : Measurable[m] (fun ω => ∫⁻ z, ψ z ∂condDistrib w r μ (r ω)) :=
    hK.comp (Measurable.of_comap_le le_rfl)
  apply ae_eq_of_ae_eq_trim (hm := hm)
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (m0 := m) (μ := μ.trim hm) hOld hNew
  intro s hs _
  rw [← lintegral_indicator hs, ← lintegral_indicator hs,
    lintegral_trim hm (hOld.indicator hs), lintegral_trim hm (hNew.indicator hs),
    lintegral_indicator (hm _ hs), lintegral_indicator (hm _ hs)]
  exact (positive_moment_set_integral m μ hm (fun ω => ψ (w ω)) (hψ.comp hw) s hs).trans
    (conditional_law_set_integral μ r w hr hw ψ hψ s hs).symm

theorem finite_square_integral_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (w : Ω → ℝ) (hw : Measurable w)
    (hfinite : (∫⁻ ω, ENNReal.ofReal (w ω ^ (2 : ℕ)) ∂μ) < ⊤) :
    Integrable w μ ∧ Integrable (fun ω => w ω ^ (2 : ℕ)) μ := by
  have hsquare : Integrable (fun ω => w ω ^ (2 : ℕ)) μ := by
    constructor
    · exact (hw.pow_const 2).aestronglyMeasurable
    · exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)).mpr hfinite
  refine ⟨?_, hsquare⟩
  apply ((integrable_const (1 : ℝ)).add hsquare).mono' hw.aestronglyMeasurable
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]
    change |w ω| ≤ 1 + w ω ^ 2
    nlinarith [sq_nonneg (|w ω| - 1 / 2), sq_abs (w ω)]

theorem canonical_noise_law_pullback {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r w : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j)) (n : ℕ) :
    (fun ω => fullNoiseLaw (μ.map (referenceNoisePath r w)) n (referenceNoisePath r w ω)) =ᵐ[μ]
      fun ω => condDistrib (w n) (fun x => referencePast n (referenceNoisePath r w x)) μ
        (referencePast n (referenceNoisePath r w ω)) := by
  have hP := reference_noise_path_measurable r w hr hw
  have hZ : Measurable (referencePast n) := measurable_fst.prodMk (past_noise_measurable n)
  have hW : Measurable (fun x : ReferenceNoisePath => x.2 n) :=
    (measurable_pi_apply n).comp measurable_snd
  have h := condDistrib_map (ν := μ) (f := referenceNoisePath r w) (X := referencePast n)
    (Y := fun x : ReferenceNoisePath => x.2 n) hZ.aemeasurable hW.aemeasurable hP.aemeasurable
  have h' := ae_of_ae_map (hZ.comp hP).aemeasurable h
  simpa only [Function.comp_def, fullNoiseLaw, referenceNoisePath] using h'

theorem source_positive_moment_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r w : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j)) (n : ℕ)
    (ψ : ℝ → ℝ≥0∞) (hψ : Measurable ψ) :
    positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ (fun ω => ψ (w n ω)) =ᵐ[μ]
      fun ω => ∫⁻ z, ψ z ∂fullNoiseLaw (μ.map (referenceNoisePath r w)) n (referenceNoisePath r w ω) := by
  rw [original_filtration_generated]
  have hZ : Measurable (fun ω => referencePast n (referenceNoisePath r w ω)) :=
    (measurable_fst.prodMk (past_noise_measurable n)).comp (reference_noise_path_measurable r w hr hw)
  filter_upwards [positive_moment_equals_conditional_law μ _ (w n) hZ (hw n) ψ hψ,
    canonical_noise_law_pullback μ r w hr hw n] with ω hm hL
  exact hm.trans (congrArg (fun L : Measure ℝ => ∫⁻ z, ψ z ∂L) hL.symm)

theorem source_square_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r w : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j)) (n : ℕ) (σ : ℝ)
    (hvar : positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
      (fun ω => ENNReal.ofReal (w n ω ^ 2)) =ᵐ[μ] fun _ => ENNReal.ofReal (σ ^ 2)) :
    Integrable (w n) μ ∧ Integrable (fun ω => w n ω ^ (2 : ℕ)) μ := by
  have hX : Measurable (fun ω => ENNReal.ofReal (w n ω ^ (2 : ℕ))) := (hw n).pow_const 2 |>.ennreal_ofReal
  have hc := positive_moment_set_integral (fullReferenceFiltration r w hr hw n) μ
    ((fullReferenceFiltration r w hr hw).le n) _ hX Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at hc
  have heq := hc.symm.trans (lintegral_congr_ae hvar)
  apply finite_square_integral_integrable μ (w n) (hw n)
  rw [heq, lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)

theorem source_conditional_mean_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r w : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j)) (n : ℕ) (hint : Integrable (w n) μ) :
    μ[w n | fullReferenceFiltration r w hr hw n] =ᵐ[μ]
      fun ω => ∫ z, z ∂fullNoiseLaw (μ.map (referenceNoisePath r w)) n (referenceNoisePath r w ω) := by
  rw [original_filtration_generated]
  have hZ : Measurable (fun ω => referencePast n (referenceNoisePath r w ω)) :=
    (measurable_fst.prodMk (past_noise_measurable n)).comp (reference_noise_path_measurable r w hr hw)
  filter_upwards [condExp_ae_eq_integral_condDistrib' hZ hint,
    canonical_noise_law_pullback μ r w hr hw n] with ω hm hL
  exact hm.trans (congrArg (fun L : Measure ℝ => ∫ z, z ∂L) hL.symm)

theorem source_noise_conditions_canonical {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r w : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j)) (σ ν : ℝ)
    (hmean : ∀ n, μ[w n | fullReferenceFiltration r w hr hw n] =ᵐ[μ] (0 : Ω → ℝ))
    (hvar : ∀ n, positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
      (fun ω => ENNReal.ofReal (w n ω ^ 2)) =ᵐ[μ] fun _ => ENNReal.ofReal (σ ^ 2))
    (hmoment : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
        (fun x => ENNReal.ofReal (|w n x| ^ ν)) ω ≤ ENNReal.ofReal K) :
    ∀ᵐ x ∂μ.map (referenceNoisePath r w), ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      (∫ z, z ∂fullNoiseLaw (μ.map (referenceNoisePath r w)) n x) = 0 ∧
      (∫⁻ z, ENNReal.ofReal (|z| ^ (2 : ℝ)) ∂fullNoiseLaw (μ.map (referenceNoisePath r w)) n x) = ENNReal.ofReal (σ ^ 2) ∧
      (∫⁻ z, ENNReal.ofReal (|z| ^ ν) ∂fullNoiseLaw (μ.map (referenceNoisePath r w)) n x) ≤ ENNReal.ofReal K := by
  let μp := μ.map (referenceNoisePath r w)
  have hψ (α : ℝ) : Measurable (fun z : ℝ => ENNReal.ofReal (|z| ^ α)) :=
    (continuous_abs.measurable.pow_const α).ennreal_ofReal
  have hdefs : ∀ᵐ ω ∂μ, ∀ n,
      (∫ z, z ∂fullNoiseLaw μp n (referenceNoisePath r w ω)) = 0 ∧
      (∫⁻ z, ENNReal.ofReal (|z| ^ (2 : ℝ)) ∂fullNoiseLaw μp n (referenceNoisePath r w ω)) = ENNReal.ofReal (σ ^ 2) ∧
      positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
        (fun x => ENNReal.ofReal (|w n x| ^ ν)) ω =
        ∫⁻ z, ENNReal.ofReal (|z| ^ ν) ∂fullNoiseLaw μp n (referenceNoisePath r w ω) := by
    apply ae_all_iff.mpr
    intro n
    have hmeanlaw := source_conditional_mean_law μ r w hr hw n
      (source_square_integrable μ r w hr hw n σ (hvar n)).1
    have hvarlaw := source_positive_moment_law μ r w hr hw n _ (hψ 2)
    have hmomlaw := source_positive_moment_law μ r w hr hw n _ (hψ ν)
    have hvar' : positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
        (fun x => ENNReal.ofReal (|w n x| ^ (2 : ℝ))) =ᵐ[μ] fun _ => ENNReal.ofReal (σ ^ 2) := by
      simpa only [Real.rpow_two, sq_abs] using hvar n
    filter_upwards [hmeanlaw, hmean n, hvarlaw, hvar', hmomlaw] with ω hml hm hvl hv hnl
    exact ⟨hml.symm.trans hm, hvl.symm.trans hv, hnl⟩
  have hpull : ∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ n,
      (∫ z, z ∂fullNoiseLaw μp n (referenceNoisePath r w ω)) = 0 ∧
      (∫⁻ z, ENNReal.ofReal (|z| ^ (2 : ℝ)) ∂fullNoiseLaw μp n (referenceNoisePath r w ω)) = ENNReal.ofReal (σ ^ 2) ∧
      (∫⁻ z, ENNReal.ofReal (|z| ^ ν) ∂fullNoiseLaw μp n (referenceNoisePath r w ω)) ≤ ENNReal.ofReal K := by
    filter_upwards [hdefs, hmoment] with ω hd hω
    obtain ⟨K, _, hK⟩ := hω
    obtain ⟨M, hM⟩ := exists_nat_ge K
    refine ⟨M, fun n => ⟨(hd n).1, (hd n).2.1, ?_⟩⟩
    rw [← (hd n).2.2]
    exact (hK n).trans (ENNReal.ofReal_le_ofReal hM)
  have hcanon := (ae_map_iff (reference_noise_path_measurable r w hr hw).aemeasurable
    (full_noise_event_measurable μp σ ν)).mpr hpull
  filter_upwards [hcanon] with x hx
  obtain ⟨M, hM⟩ := hx
  exact ⟨M, by positivity, hM⟩

theorem bounded_reference_pushforward {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (r : Ω → ℕ → ℝ) (hr : Measurable r)
    (hbound : ∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ j, |r ω j| ≤ K) :
    ∀ᵐ a ∂μ.map r, ∃ K : ℕ, ∀ j, |a j| ≤ (K : ℝ) := by
  have hmeas : MeasurableSet {a : ℕ → ℝ | ∃ K : ℕ, ∀ j, |a j| ≤ (K : ℝ)} := by
    have heq : {a : ℕ → ℝ | ∃ K : ℕ, ∀ j, |a j| ≤ (K : ℝ)} =
        ⋃ K : ℕ, ⋂ j : ℕ, {a : ℕ → ℝ | |a j| ≤ (K : ℝ)} := by ext a; simp
    rw [heq]
    exact MeasurableSet.iUnion fun K => MeasurableSet.iInter fun j =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply j)) measurable_const
  apply (ae_map_iff hr.aemeasurable hmeas).mpr
  filter_upwards [hbound] with ω hω
  obtain ⟨K, hK⟩ := hω
  obtain ⟨M, hM⟩ := exists_nat_ge K
  exact ⟨M, fun j => (hK j).trans hM⟩

theorem guo_reference_noise_bridge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (r w : ℕ → Ω → ℝ)
    (hr : ∀ j, Measurable (r j)) (hw : ∀ j, Measurable (w j)) (σ ν : ℝ)
    (hmean : ∀ n, μ[w n | fullReferenceFiltration r w hr hw n] =ᵐ[μ] (0 : Ω → ℝ))
    (hvar : ∀ n, positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
      (fun ω => ENNReal.ofReal (w n ω ^ 2)) =ᵐ[μ] fun _ => ENNReal.ofReal (σ ^ 2))
    (hmoment : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      positiveConditionalMoment (fullReferenceFiltration r w hr hw n) μ
        (fun x => ENNReal.ofReal (|w n x| ^ ν)) ω ≤ ENNReal.ofReal K)
    (hreference : ∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ j, |r j ω| ≤ K) :
    let μp := μ.map (referenceNoisePath r w)
    ∀ᵐ a ∂μp.map Prod.fst,
      (∃ M : ℕ, ∀ j, |a j| ≤ (M : ℝ)) ∧
      IndepFun (fun x : ReferenceNoisePath => x.1) (fun x => x.2) (condDistrib id Prod.fst μp a) ∧
      (∀ᵐ x ∂condDistrib id Prod.fst μp a, ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
        (∫ z, z ∂pastNoiseLaw (condDistrib id Prod.fst μp a) n x) = 0 ∧
        (∫⁻ z, ENNReal.ofReal (|z| ^ (2 : ℝ)) ∂pastNoiseLaw (condDistrib id Prod.fst μp a) n x) = ENNReal.ofReal (σ ^ 2) ∧
        (∫⁻ z, ENNReal.ofReal (|z| ^ ν) ∂pastNoiseLaw (condDistrib id Prod.fst μp a) n x) ≤ ENNReal.ofReal K) := by
  let μp := μ.map (referenceNoisePath r w)
  have hc := reference_noise_conditions_preserved μp σ ν
    (source_noise_conditions_canonical μ r w hr hw σ ν hmean hvar hmoment)
  have hmap : μp.map Prod.fst = μ.map (fun ω j => r j ω) := by
    rw [Measure.map_map measurable_fst (reference_noise_path_measurable r w hr hw)]
    rfl
  have hb : ∀ᵐ a ∂μp.map Prod.fst, ∃ M : ℕ, ∀ j, |a j| ≤ (M : ℝ) := by
    rw [hmap]
    exact bounded_reference_pushforward μ _ (measurable_pi_lambda _ hr) hreference
  filter_upwards [hb, conditioned_reference_independent μp, hc] with a hba hia hca
  exact ⟨hba, hia, hca⟩

end Paper002
