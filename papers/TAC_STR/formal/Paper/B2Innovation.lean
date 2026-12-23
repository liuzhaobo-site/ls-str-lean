import Paper.B2Augmented
import Paper.InnovationBlocks
import Paper.OuterSource
import LegacyPaper002.RestartMoment
import LegacyPaper002.PositiveMomentTools

set_option autoImplicit false
namespace GramCov.SourceWeak
open MeasureTheory Filter Matrix RLS
open scoped BigOperators ProbabilityTheory ENNReal

/-- Original scalar nonnegative conditional moments imply the actual finite block moment, with no independence hypothesis. -/
theorem source_innovation_block_high_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (hw : ∀ j,StronglyMeasurable[ℱ (j+1)] (w j))
    (s K : ℝ) (hs : 2<s) (hK : 0≤K)
    (hMoment : ∀ j,Paper002.positiveConditionalMoment (ℱ j) μ
      (fun ω => ENNReal.ofReal (|w j ω|^s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K)
    (a b : ℕ) :
    Paper002.positiveConditionalMoment (ℱ a) μ
      (fun ω => ENNReal.ofReal (innovationSize (fun i : Fin b => w (a+i.val) ω)^s)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal ((b:ℝ)^(s/2-1)*((b:ℝ)*K)) := by
  let D : ℝ := (b:ℝ)^(s/2-1)
  let X : Fin b → Ω → ℝ≥0∞ := fun i ω => ENNReal.ofReal (|w (a+i.val) ω|^s)
  have hD : 0≤D := Real.rpow_nonneg (Nat.cast_nonneg b) _
  have hX (i : Fin b) : Measurable (X i) :=
    ((continuous_abs.measurable.comp ((hw (a+i.val)).mono (ℱ.le (a+i.val+1))).measurable).pow_const s).ennreal_ofReal
  have hXi (i : Fin b) : Paper002.positiveConditionalMoment (ℱ a) μ (X i) ≤ᵐ[μ] fun _ => ENNReal.ofReal K :=
    Paper002.Moment.positive_moment_bound_tower (ℱ a) (ℱ (a+i.val)) μ
      (ℱ.mono (Nat.le_add_right a i.val)) (ℱ.le (a+i.val)) (X i) (hX i) (ENNReal.ofReal K) (hMoment (a+i.val))
  have hW : Measurable (fun ω => (fun i : Fin b => w (a+i.val) ω)) :=
    measurable_pi_iff.mpr (fun i => ((hw (a+i.val)).mono (ℱ.le (a+i.val+1))).measurable)
  have hV : Measurable (fun ω => ENNReal.ofReal (innovationSize (fun i : Fin b => w (a+i.val) ω)^s)) :=
    ((innovation_size_measurable _ hW).pow_const s).ennreal_ofReal
  have hdom : (fun ω => ENNReal.ofReal (innovationSize (fun i : Fin b => w (a+i.val) ω)^s)) ≤ᵐ[μ]
      fun ω => ENNReal.ofReal D*∑ i : Fin b,X i ω := by
    filter_upwards with ω
    have hh := Paper002.Moment.euclidean_power_coordinate_bound (fun i : Fin b => w (a+i.val) ω) s hs
    apply (ENNReal.ofReal_le_ofReal hh).trans_eq
    rw [ENNReal.ofReal_mul hD,ENNReal.ofReal_sum_of_nonneg
      (fun i _ => Real.rpow_nonneg (abs_nonneg (w (a+i.val) ω)) s)]
  have hsum := Paper002.Moment.positive_moment_finset_sum (Finset.univ : Finset (Fin b))
    (ℱ a) μ (ℱ.le a) X hX
  have hpull := Paper002.Moment.positive_moment_pullout (ℱ a) μ (ℱ.le a)
    (fun ω => ∑ i : Fin b,X i ω) (fun _ => ENNReal.ofReal D)
    (Finset.measurable_fun_sum Finset.univ (fun i _ => hX i)) measurable_const
  have hmono := Paper002.Moment.positive_moment_mono (ℱ a) μ (ℱ.le a) _ _ hV
    (measurable_const.mul (Finset.measurable_fun_sum Finset.univ (fun i _ => hX i))) hdom
  have hall := ae_all_iff.mpr hXi
  filter_upwards [hsum,hpull,hmono,hall] with ω hsum hpull hmono hall
  rw [hpull,hsum] at hmono
  have hb : (∑ i : Fin b,Paper002.positiveConditionalMoment (ℱ a) μ (X i) ω)≤
      ∑ _i : Fin b,ENNReal.ofReal K := Finset.sum_le_sum (fun i _ => hall i)
  have hh := hmono.trans (mul_le_mul_left' hb (ENNReal.ofReal D))
  convert hh using 1
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,D]
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg b) _),ENNReal.ofReal_mul (Nat.cast_nonneg b),ENNReal.ofReal_natCast]

noncomputable def residueFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (a b : ℕ) : Filtration ℕ mΩ where
  seq n := ℱ (a+n*b)
  mono' := fun i j hij => ℱ.mono (Nat.add_le_add_left (Nat.mul_le_mul_right b hij) a)
  le' := fun n => ℱ.le (a+n*b)

noncomputable def sourceInnovationBlock {Ω : Type*} (w : ℕ → Ω → ℝ) (a b : ℕ) :
    ℕ → Ω → Vec b := fun n ω i => w (a+n*b+i.val) ω

/-- The original scalar moment hypothesis supplies L2 of every innovation on the localized law. -/
theorem scalar_noise_L2_from_high_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (hw : ∀ j,StronglyMeasurable[ℱ (j+1)] (w j))
    (s K : ℝ) (hs : 2<s)
    (hMoment : ∀ j,Paper002.positiveConditionalMoment (ℱ j) μ
      (fun ω => ENNReal.ofReal (|w j ω|^s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K) :
    ∀ j,MemLp (w j) 2 μ := by
  intro j
  have hp := Paper002.Moment.memLp_of_positive_power_bound (ℱ j) μ (ℱ.le j) (w j)
    ((hw j).mono (ℱ.le (j+1))).measurable s K (by linarith) (hMoment j)
  apply hp.mono_exponent
  simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hs.le

/-- On each actual residue filtration, the disjoint source innovation block is adapted at its endpoint. -/
theorem source_innovation_block_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀ j,StronglyMeasurable[ℱ (j+1)] (w j)) (a b n : ℕ) :
    StronglyMeasurable[residueFiltration ℱ a b (n+1)] (sourceInnovationBlock w a b n) := by
  letI : MeasurableSpace Ω := residueFiltration ℱ a b (n+1)
  apply Measurable.stronglyMeasurable
  apply measurable_pi_iff.mpr
  intro i
  apply StronglyMeasurable.measurable
  exact (hw (a+n*b+i.val)).mono (ℱ.mono (by
    have hi := i.isLt
    rw [Nat.add_mul,Nat.one_mul]
    omega))

/-- Conditional centering of the actual chronological block follows from the original martingale differences. -/
theorem source_innovation_block_mean {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hmean : ∀ j,μ[w j | ℱ j] =ᵐ[μ] fun _ => 0) (a b n : ℕ) (i : Fin b) :
    μ[fun ω => sourceInnovationBlock w a b n ω i | residueFiltration ℱ a b n] =ᵐ[μ] fun _ => 0 := by
  exact innovation_block_conditional_mean μ ℱ w hmean (a+n*b) i

/-- Original scalar variance and the scalar high moment give the full true block covariance, without independence. -/
theorem source_innovation_block_covariance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (hw : ∀ j,StronglyMeasurable[ℱ (j+1)] (w j))
    (s K σ2 : ℝ) (hs : 2<s)
    (hMoment : ∀ j,Paper002.positiveConditionalMoment (ℱ j) μ
      (fun ω => ENNReal.ofReal (|w j ω|^s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K)
    (hmean : ∀ j,μ[w j | ℱ j] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ j,μ[fun ω => w j ω*w j ω | ℱ j] =ᵐ[μ] fun _ => σ2)
    (a b n : ℕ) (i j : Fin b) :
    μ[fun ω => sourceInnovationBlock w a b n ω i*sourceInnovationBlock w a b n ω j |
      residueFiltration ℱ a b n] =ᵐ[μ] fun _ => σ2*(1:Mat b) i j := by
  have hh := innovation_block_conditional_covariance μ ℱ w σ2 hw
    (scalar_noise_L2_from_high_moment μ ℱ w hw s K hs hMoment) hmean hvar (a+n*b) i j
  simpa only [sourceInnovationBlock,residueFiltration,Matrix.one_apply,mul_ite,mul_one,mul_zero] using hh

/-- The actual disjoint innovation process has the A3 nonnegative conditional high moment from the original scalar condition. -/
theorem source_innovation_process_high_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (hw : ∀ j,StronglyMeasurable[ℱ (j+1)] (w j))
    (s K : ℝ) (hs : 2<s) (hK : 0≤K)
    (hMoment : ∀ j,Paper002.positiveConditionalMoment (ℱ j) μ
      (fun ω => ENNReal.ofReal (|w j ω|^s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K)
    (a b n : ℕ) :
    Paper002.positiveConditionalMoment (residueFiltration ℱ a b n) μ
      (fun ω => ENNReal.ofReal (innovationSize (sourceInnovationBlock w a b n ω)^s)) ≤ᵐ[μ]
      fun _ => ENNReal.ofReal ((b:ℝ)^(s/2-1)*((b:ℝ)*K)) := by
  exact source_innovation_block_high_moment μ ℱ w hw s K hs hK hMoment (a+n*b) b

/-- The actual conditional comparison at a residue start also holds at the original initial sigma algebra. -/
theorem conditional_comparison_lower_to_initial {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m n : MeasurableSpace Ω) (hmn : m≤n) (hn : n≤mΩ)
    (X : Ω → ℝ) (c : ℝ) (hX : (fun _ => c) ≤ᵐ[μ] μ[X | n]) :
    (fun _ => c) ≤ᵐ[μ] μ[X | m] := by
  have ht := condExp_condExp_of_le (μ:=μ) (f:=X) hmn hn
  have hh := condExp_mono (m:=m) (integrable_const c) (integrable_condExp (f:=X) (m:=n)) hX
  rw [condExp_const (hmn.trans hn) c] at hh
  exact hh.trans_eq ht

end GramCov.SourceWeak

namespace GramCov.SourceWeak
open Polynomial MeasureTheory Filter Matrix RLS
open scoped BigOperators ProbabilityTheory ENNReal MatrixOrder Matrix.Norms.Operator

/-- Actual original scalar noise hypotheses directly yield the one augmented comparison on every true residue clock. -/
theorem source_scalar_frozen_augmented_comparison_constants (p q d : ℕ) (A B : ℝ[X])
    (T : (Fin d → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (δ Mref s K σ2 : ℝ) (hδ : 0≤δ) (href : 0≤Mref) (hs : 2<s) (hK : 0≤K) (hσ : 0<σ2) :
    ∃ c : ℝ,0<c ∧ ∀ η : ℝ,0<η → ∃ E : ℝ,0≤E ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ mΩ) (a : ℕ) (hTropp : NormalizedMatrixLowerBound μ (residueFiltration ℱ a (p+q-1)) (d+1))
      (w : ℕ → Ω → ℝ) (hw : ∀ j,StronglyMeasurable[ℱ (j+1)] (w j))
      (hMoment : ∀ j,Paper002.positiveConditionalMoment (ℱ j) μ
        (fun ω => ENNReal.ofReal (|w j ω|^s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K)
      (hmean : ∀ j,μ[w j | ℱ j] =ᵐ[μ] fun _ => 0)
      (hvar : ∀ j,μ[fun ω => w j ω*w j ω | ℱ j] =ᵐ[μ] fun _ => σ2)
      (R : ℤ → Ω → ℝ) (hR : ∀ j : ℤ,StronglyMeasurable[ℱ 0] (R j))
      (hRb : ∀ ω j,|R j ω|≤Mref)
      (e : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (he : ∀ n,StronglyMeasurable[ℱ n] (e n)),
      let W := sourceInnovationBlock w a (p+q-1)
      let f := fun n ω => WithLp.ofLp (boundedErrorExtension δ (e (a+n*(p+q-1)) ω))
      let m := fun n ω => frozenComparisonReference p q d A B T (fun j => R j ω) ((a+(n+1)*(p+q-1):ℕ):ℤ)
      let C := fun n ω => frozenComparisonNoise p q d A B T (f n ω)
      let v := fun n ω => predictiveAugmentationMatrix d (f n ω)*ᵥm n ω
      let F := fun n ω => predictiveAugmentationMatrix d (f n ω)*C n ω
      (fun _ => 1-η) ≤ᵐ[μ]
        μ[({ω | ∀ n,c •
          (∑ j ∈ Finset.range n,(vecMulVec (v j ω) (v j ω)+F j ω*(F j ω)ᵀ))-
          (∑ j ∈ Finset.range n,vecMulVec
            (Fin.cons (-(f j ω ⬝ᵥ(m j ω+C j ω*ᵥW j ω))) (m j ω+C j ω*ᵥW j ω))
            (Fin.cons (-(f j ω ⬝ᵥ(m j ω+C j ω*ᵥW j ω))) (m j ω+C j ω*ᵥW j ω)))≤
          E • (1:Mat (d+1))}.indicator (fun _ => (1:ℝ))) | ℱ 0] := by
  let b := p+q-1
  let Kb : ℝ := (b:ℝ)^(s/2-1)*((b:ℝ)*K)
  have hKb : 0≤Kb := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (Nat.cast_nonneg _) hK)
  obtain ⟨c,hc,hcomp⟩ := actual_frozen_augmented_comparison_constants p q d A B T δ Mref s Kb σ2 hδ href hs hKb hσ
  refine ⟨c,hc,?_⟩
  intro η hη
  obtain ⟨E,hE,hprob⟩ := hcomp η hη
  refine ⟨E,hE,?_⟩
  intro Ω mΩ μ hμ ℱ a hTropp w hw hMoment hmean hvar R hR hRb e he
  have hR' (j : ℤ) : StronglyMeasurable[residueFiltration ℱ a b 0] (R j) :=
    (hR j).mono (ℱ.mono (Nat.zero_le _))
  have hp := hprob μ (residueFiltration ℱ a b) hTropp (sourceInnovationBlock w a b)
    (fun n => source_innovation_block_adapted ℱ w hw a b n)
    R hR' hRb (fun n => ((a+(n+1)*b:ℕ):ℤ))
    (fun n ω => e (a+n*b) ω) (fun n => he (a+n*b))
    (fun n => source_innovation_process_high_moment μ ℱ w hw s K hs hK hMoment a b n)
    (fun n i => source_innovation_block_mean μ ℱ w hmean a b n i)
    (fun n i j => source_innovation_block_covariance μ ℱ w hw s K σ2 hs hMoment hmean hvar a b n i j)

  have hi := conditional_comparison_lower_to_initial μ (ℱ 0) (residueFiltration ℱ a b 0)
    (ℱ.mono (Nat.zero_le _)) (ℱ.le _) _ (1-η) hp
  simpa only [residueFiltration,Nat.zero_mul,Nat.add_zero] using hi

end GramCov.SourceWeak
