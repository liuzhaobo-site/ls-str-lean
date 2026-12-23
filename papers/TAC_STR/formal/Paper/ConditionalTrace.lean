import Paper.ConditionalGram
import Paper.GramMeasurable
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

namespace GramCov
open Matrix RLS MeasureTheory
open scoped ProbabilityTheory

theorem conditional_random_finite_linear {Ω I : Type*} [Fintype I]
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (f a : I → Ω → ℝ)
    (hf : ∀ i, Integrable (f i) μ) (ha : ∀ i, StronglyMeasurable[m] (a i))
    (hg : Integrable (fun ω => ∑ i, a i ω * f i ω) μ) :
    μ[fun ω => ∑ i, a i ω * f i ω | m] =ᵐ[μ]
      fun ω => ∑ i, a i ω * μ[f i | m] ω := by
  classical
  let E : ℕ → Set Ω := fun n => {ω | ∀ i, ‖a i ω‖ ≤ (n : ℝ)}
  have hE (n : ℕ) : MeasurableSet[m] (E n) := by
    letI : MeasurableSpace Ω := m
    simpa only [E, Set.setOf_forall] using
      (MeasurableSet.iInter fun i => measurableSet_le (ha i).measurable.norm
        (measurable_const : Measurable[m] (fun _ : Ω => (n : ℝ))))
  let b : ℕ → I → Ω → ℝ := fun n i => (E n).indicator (a i)
  have hb (n : ℕ) (i : I) : StronglyMeasurable[m] (b n i) := (ha i).indicator (hE n)
  have hbb (n : ℕ) (i : I) (ω : Ω) : ‖b n i ω‖ ≤ (n : ℝ) := by
    by_cases h : ω ∈ E n
    · simpa only [b, Set.indicator_of_mem h] using h i
    · simp only [b, Set.indicator_of_notMem h, norm_zero]
      exact Nat.cast_nonneg n
  have hi (n : ℕ) (i : I) : Integrable (fun ω => b n i ω * f i ω) μ :=
    (hf i).bdd_mul ((hb n i).mono hm).aestronglyMeasurable ⟨n, hbb n i⟩
  have he (n : ℕ) : (fun ω => ∑ i, b n i ω * f i ω) =
      (E n).indicator (fun ω => ∑ i, a i ω * f i ω) := by
    funext ω
    by_cases h : ω ∈ E n <;> simp [b, h]
  have hlocal (n : ℕ) : ∀ᵐ ω ∂μ, ω ∈ E n →
      μ[fun ω => ∑ i, a i ω * f i ω | m] ω = ∑ i, a i ω * μ[f i | m] ω := by
    have hs := condExp_finset_sum (μ := μ) (s := Finset.univ) (fun i _ => hi n i) m
    have hp : ∀ᵐ ω ∂μ, ∀ i, μ[b n i * f i | m] ω = b n i ω * μ[f i | m] ω := by
      apply ae_all_iff.mpr
      intro i
      exact condExp_stronglyMeasurable_mul_of_bound hm (hb n i) (hf i) n
        (Filter.Eventually.of_forall (hbb n i))
    have hce := condExp_indicator hg (hE n)
    have hsum : (∑ i, fun ω => b n i ω * f i ω) =
        (E n).indicator (fun ω => ∑ i, a i ω * f i ω) := by
      rw [← he n]
      funext ω
      simp only [Finset.sum_apply]
    rw [hsum] at hs
    filter_upwards [hs, hp, hce] with ω hs hp hce hω
    simp only [Finset.sum_apply] at hs
    rw [hce, Set.indicator_of_mem hω] at hs
    rw [hs]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [b, Set.indicator_of_mem hω] using hp i
  have hall := ae_all_iff.mpr hlocal
  filter_upwards [hall] with ω hall
  obtain ⟨n, hn⟩ := exists_nat_gt (∑ i, ‖a i ω‖)
  apply hall n
  intro i
  exact (Finset.single_le_sum (fun j _ => norm_nonneg (a j ω)) (Finset.mem_univ i)).trans hn.le

theorem trace_product_expansion {d : ℕ} (P A : Mat d) :
    Matrix.trace (P * A) = ∑ ij : Fin d × Fin d, P ij.1 ij.2 * A ij.2 ij.1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]

theorem conditional_random_trace {Ω : Type*}
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {d : ℕ} (P A : Ω → Mat d)
    (hP : ∀ i j, StronglyMeasurable[m] (fun ω => P ω i j))
    (hA : ∀ i j, Integrable (fun ω => A ω i j) μ)
    (ht : Integrable (fun ω => Matrix.trace (P ω * A ω)) μ) :
    μ[fun ω => Matrix.trace (P ω * A ω) | m] =ᵐ[μ]
      fun ω => Matrix.trace (P ω * conditionalMatrix m μ A ω) := by
  have h := conditional_random_finite_linear m μ hm
    (fun ij : Fin d × Fin d => fun ω => A ω ij.2 ij.1)
    (fun ij => fun ω => P ω ij.1 ij.2)
    (fun ij => hA ij.2 ij.1) (fun ij => hP ij.1 ij.2)
    (by simpa only [trace_product_expansion] using ht)
  simpa only [trace_product_expansion, conditionalMatrix] using h

theorem reference_dual_energy_integrable {Ω I : Type*} [Fintype I]
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (hm : m ≤ mΩ)
    {b d : ℕ} (z : I → Ω → Vec b) (v : I → Ω → Vec d)
    (hz : ∀ j r, MemLp (fun ω => z j ω r) 2 μ)
    (hv : ∀ j i, StronglyMeasurable[m] (fun ω => v j ω i))
    (hvb : ∀ j i, ∃ D, ∀ ω, ‖v j ω i‖ ≤ D)
    (hP : ∀ i j, StronglyMeasurable[m] (fun ω => gramInverse
      (referenceGram (fun j => v j ω)) (reference_gram_positive (fun j => v j ω)).1 i j)) :
    Integrable (fun ω => Matrix.trace
      (referenceCross (fun j => z j ω) (fun j => v j ω) *
        gramInverse (referenceGram (fun j => v j ω)) (reference_gram_positive (fun j => v j ω)).1 *
        (referenceCross (fun j => z j ω) (fun j => v j ω))ᵀ)) μ := by
  let C := fun ω => referenceCross (fun j => z j ω) (fun j => v j ω)
  let P := fun ω => gramInverse (referenceGram (fun j => v j ω))
    (reference_gram_positive (fun j => v j ω)).1
  have hC (r : Fin b) (i : Fin d) : MemLp (fun ω => C ω r i) 2 μ :=
    reference_cross_entry_memLp m μ hm z v hz hv hvb r i
  have hA (i j : Fin d) : AEStronglyMeasurable (fun ω => ((C ω)ᵀ * C ω) i j) μ := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
      Finset.aestronglyMeasurable_fun_sum Finset.univ
        (fun r _ => (hC r i).1.mul (hC r j).1)
  have hγ : AEStronglyMeasurable (fun ω => Matrix.trace (P ω * ((C ω)ᵀ * C ω))) μ := by
    simp_rw [trace_product_expansion]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ
      (fun ij _ => ((hP ij.1 ij.2).mono hm).aestronglyMeasurable.mul (hA ij.2 ij.1))
  have he (ω : Ω) : Matrix.trace (P ω * ((C ω)ᵀ * C ω)) = Matrix.trace (C ω * P ω * (C ω)ᵀ) := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle (P ω) (C ω)ᵀ (C ω)
  have hγ' : AEStronglyMeasurable (fun ω => Matrix.trace (C ω * P ω * (C ω)ᵀ)) μ :=
    hγ.congr (Filter.Eventually.of_forall he)
  have hdom : Integrable (fun ω => ∑ j, ∑ r, z j ω r ^ 2) μ := by
    apply integrable_finset_sum
    intro j _
    apply integrable_finset_sum
    intro r _
    simpa only [sq] using (hz j r).integrable_mul (hz j r)
  apply hdom.mono' hγ'
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (gram_dual_energy_nonnegative _
    (reference_gram_positive (fun j => v j ω)) (C ω))]
  exact reference_dual_energy_upper (fun j => z j ω) (fun j => v j ω)

theorem conditional_reference_dual_trace {Ω I : Type*} [Fintype I]
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {b d : ℕ} (z : I → Ω → Vec b) (v : I → Ω → Vec d)
    (κ : ℝ) (hκ : 0 ≤ κ) (hz : ∀ j r, MemLp (fun ω => z j ω r) 2 μ)
    (hv : ∀ j i, StronglyMeasurable[m] (fun ω => v j ω i))
    (hvb : ∀ j i, ∃ D, ∀ ω, ‖v j ω i‖ ≤ D)
    (hP : ∀ i j, StronglyMeasurable[m] (fun ω => gramInverse
      (referenceGram (fun j => v j ω)) (reference_gram_positive (fun j => v j ω)).1 i j))
    (hcov : ∀ x : Vec d,
      μ[fun ω => ∑ r, (referenceCross (fun j => z j ω) (fun j => v j ω) *ᵥ x) r ^ 2 | m] ≤ᵐ[μ]
      fun ω => κ * ∑ j, (v j ω ⬝ᵥ x) ^ 2) :
    μ[fun ω => Matrix.trace
      (referenceCross (fun j => z j ω) (fun j => v j ω) *
        gramInverse (referenceGram (fun j => v j ω)) (reference_gram_positive (fun j => v j ω)).1 *
        (referenceCross (fun j => z j ω) (fun j => v j ω))ᵀ) | m] ≤ᵐ[μ]
      fun _ => κ * (d : ℝ) := by
  let C := fun ω => referenceCross (fun j => z j ω) (fun j => v j ω)
  let G := fun ω => referenceGram (fun j => v j ω)
  let P := fun ω => gramInverse (G ω) (reference_gram_positive (fun j => v j ω)).1
  have hC (r : Fin b) (i : Fin d) : MemLp (fun ω => C ω r i) 2 μ :=
    reference_cross_entry_memLp m μ hm z v hz hv hvb r i
  have hA (i j : Fin d) : Integrable (fun ω => ((C ω)ᵀ * C ω) i j) μ := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
      integrable_finset_sum Finset.univ (fun r _ => (hC r i).integrable_mul (hC r j))
  have he (ω : Ω) : Matrix.trace (P ω * ((C ω)ᵀ * C ω)) = Matrix.trace (C ω * P ω * (C ω)ᵀ) := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle (P ω) (C ω)ᵀ (C ω)
  have hi := reference_dual_energy_integrable m μ hm z v hz hv hvb hP
  have hi' : Integrable (fun ω => Matrix.trace (P ω * ((C ω)ᵀ * C ω))) μ :=
    hi.congr (Filter.Eventually.of_forall fun ω => (he ω).symm)
  have hc := conditional_random_trace m μ hm P (fun ω => (C ω)ᵀ * C ω) hP hA hi'
  have hg := conditional_reference_gram_domination m μ hm z v κ hz hv hvb hcov
  have he' : (fun ω => Matrix.trace (C ω * P ω * (C ω)ᵀ)) =
      fun ω => Matrix.trace (P ω * ((C ω)ᵀ * C ω)) := by
    funext ω
    exact (he ω).symm
  change μ[fun ω => Matrix.trace (C ω * P ω * (C ω)ᵀ) | m] ≤ᵐ[μ] _
  rw [he']
  filter_upwards [hc, hg] with ω hc hg
  rw [hc]
  exact gram_covariance_trace_bound (G ω) _ (reference_gram_positive (fun j => v j ω)) κ hκ hg

theorem innovation_memLp_of_positive_variance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (variance : ℝ) (hvar0 : 0 < variance)
    (hw : ∀ i, StronglyMeasurable[F (i + 1)] (w i))
    (hvar : ∀ i, μ[fun ω => w i ω * w i ω | F i] =ᵐ[μ] fun _ => variance) :
    ∀ i, MemLp (w i) 2 μ := by
  intro i
  have hint : Integrable (fun ω => w i ω * w i ω) μ := by
    by_cases hμ : μ = 0
    · rw [hμ]
      exact integrable_zero_measure
    · haveI : Filter.NeBot (ae μ) := ae_neBot.mpr hμ
      by_contra hn
      have h := hvar i
      rw [condExp_of_not_integrable hn] at h
      obtain ⟨ω, hω⟩ := h.exists
      exact (ne_of_gt hvar0) hω.symm
  exact (memLp_two_iff_integrable_sq ((hw i).mono (F.le (i + 1))).aestronglyMeasurable).mpr
    (by simpa only [sq] using hint)

theorem conditional_reference_dual_trace_complete {Ω I : Type*} [Fintype I]
    (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {b d : ℕ} (z : I → Ω → Vec b) (v : I → Ω → Vec d)
    (κ : ℝ) (hκ : 0 ≤ κ) (hz : ∀ j r, MemLp (fun ω => z j ω r) 2 μ)
    (hv : ∀ j i, StronglyMeasurable[m] (fun ω => v j ω i))
    (hvb : ∀ j i, ∃ D, ∀ ω, ‖v j ω i‖ ≤ D)
    (hcov : ∀ x : Vec d,
      μ[fun ω => ∑ r, (referenceCross (fun j => z j ω) (fun j => v j ω) *ᵥ x) r ^ 2 | m] ≤ᵐ[μ]
      fun ω => κ * ∑ j, (v j ω ⬝ᵥ x) ^ 2) :
    μ[fun ω => Matrix.trace
      (referenceCross (fun j => z j ω) (fun j => v j ω) *
        gramInverse (referenceGram (fun j => v j ω)) (reference_gram_positive (fun j => v j ω)).1 *
        (referenceCross (fun j => z j ω) (fun j => v j ω))ᵀ) | m] ≤ᵐ[μ]
      fun _ => κ * (d : ℝ) := by
  exact conditional_reference_dual_trace m μ hm z v κ hκ hz hv hvb
    (reference_gram_inverse_stronglyMeasurable m v hv) hcov

theorem finite_state_covariance_and_dual_trace {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (variance : ℝ) (hvar0 : 0 < variance)
    (hw : ∀ i, StronglyMeasurable[F (i + 1)] (w i))
    (hmean : ∀ i, μ[w i | F i] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ i, μ[fun ω => w i ω * w i ω | F i] =ᵐ[μ] fun _ => variance)
    {b d : ℕ} (c : Fin b → ℕ → ℝ) (hc : ∀ r, Summable (fun j => |c r j|))
    (n : ℕ) (v : Fin n → Ω → Vec d)
    (hv : ∀ j i, StronglyMeasurable[F 0] (fun ω => v j ω i))
    (hvb : ∀ j i, ∃ D, ∀ ω, ‖v j ω i‖ ≤ D) :
    let C := fun ω => referenceCross (fun j => finiteNoiseState c w n j ω) (fun j => v j ω)
    let G := fun ω => referenceGram (fun j => v j ω)
    let κ := variance * ∑ r, (∑' j, |c r j|) ^ 2
    (∀ᵐ ω ∂μ, ∀ x : Vec d, x ⬝ᵥ (conditionalMatrix (F 0) μ (fun ω => (C ω)ᵀ * C ω) ω *ᵥ x) ≤
      κ * (x ⬝ᵥ (G ω *ᵥ x))) ∧
    (μ[fun ω => Matrix.trace (C ω * gramInverse (G ω)
      (reference_gram_positive (fun j => v j ω)).1 * (C ω)ᵀ) | F 0] ≤ᵐ[μ]
      fun _ => κ * (d : ℝ)) := by
  dsimp only
  have hL2 := innovation_memLp_of_positive_variance μ F w variance hvar0 hw hvar
  constructor
  · exact finite_state_gram_covariance μ F w variance hvar0.le hw hL2 hmean hvar c hc n v hv hvb
  · apply conditional_reference_dual_trace_complete (F 0) μ (F.le 0) (finiteNoiseState c w n) v _
      (mul_nonneg hvar0.le (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      (finite_noise_state_memLp μ c w hL2 n) hv hvb
    intro x
    have ha (j : Fin n) : StronglyMeasurable[F 0] (fun ω => v j ω ⬝ᵥ x) :=
      Finset.stronglyMeasurable_fun_sum _ fun i _ => (hv j i).mul_const (x i)
    have h := martingale_stable_filter_covariance μ F w variance hvar0.le hw hL2 hmean hvar
      c hc n (fun j ω => v j ω ⬝ᵥ x) ha (finite_reference_projection_bound v hvb x)
    have he (ω : Ω) (r : Fin b) :
        (referenceCross (fun j => finiteNoiseState c w n j ω) (fun j => v j ω) *ᵥ x) r =
          ∑ j, (∑ i, causalKernel (c r) i j * w i.val ω) * (v j ω ⬝ᵥ x) := by
      rw [cross_action]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, finiteNoiseState, mul_comm]
    simpa only [he, mul_assoc] using h

end GramCov
