import LegacyPaper002.NoiseReplacement
import Mathlib.Probability.Martingale.OptionalStopping

set_option autoImplicit false

namespace Paper002

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory Topology

theorem scalar_potential_drift (S e u σ : ℝ) (hS : 0 < S) :
    (S * e / (S + u ^ 2)) ^ 2 + (u / (S + u ^ 2)) ^ 2 * σ ^ 2 + σ ^ 2 / (S + u ^ 2)
      ≤ e ^ 2 + σ ^ 2 / S := by
  have hD : 0 < S + u ^ 2 := by positivity
  field_simp
  nlinarith [sq_nonneg (u * σ), sq_nonneg (u * e), sq_nonneg (u ^ 2 * e),
    mul_nonneg (sq_nonneg (u * e)) hS.le]

theorem nonnegative_supermartingale_finite_max {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ)
    (hZ : Supermartingale Z F μ) (hpos : ∀ n ω, 0 ≤ Z n ω) (a : ℝ) (N : ℕ) :
    a * μ.real {ω | ∃ n, n ≤ N ∧ a ≤ Z n ω} ≤ ∫ ω, Z 0 ω ∂μ := by
  let τ := hitting Z (Set.Ici a) 0 N
  have hτ : IsStoppingTime F τ := hitting_isStoppingTime hZ.adapted measurableSet_Ici
  have hτN : ∀ ω, τ ω ≤ N := hitting_le
  have hint := integrable_stoppedValue ℕ hτ hZ.integrable hτN
  have hbound := hZ.neg.expected_stoppedValue_mono (isStoppingTime_const F 0) hτ
    (fun _ => Nat.zero_le _) hτN
  have hbound' : ∫ ω, stoppedValue Z τ ω ∂μ ≤ ∫ ω, Z 0 ω ∂μ := by
    simpa only [stoppedValue, Pi.neg_apply, integral_neg, neg_le_neg_iff] using hbound
  let E := {ω | ∃ n, n ≤ N ∧ a ≤ Z n ω}
  have hE : MeasurableSet E := by
    simp only [E, Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro n
    by_cases hn : n ≤ N
    · simpa only [hn, true_and] using
        (measurableSet_le (measurable_const (a := a))
          ((hZ.stronglyMeasurable n).measurable.mono (F.le n) le_rfl))
    · simp [hn]
  have hle : E.indicator (fun _ => a) ≤ stoppedValue Z τ := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      apply stoppedValue_hitting_mem
      obtain ⟨n, hn, hz⟩ := hω
      exact ⟨n, ⟨Nat.zero_le n, hn⟩, hz⟩
    · rw [Set.indicator_of_notMem hω]
      exact hpos _ _
  have hi := integral_mono_ae ((integrable_const a).indicator hE) hint
    (Eventually.of_forall hle)
  have heq : (∫ ω, E.indicator (fun _ => a) ω ∂μ) = a * μ.real E := by
    rw [integral_indicator hE]
    simp [measureReal_def, smul_eq_mul, mul_comm]
  rw [heq] at hi
  exact hi.trans hbound'

theorem nonnegative_supermartingale_max {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ)
    (hZ : Supermartingale Z F μ) (hpos : ∀ n ω, 0 ≤ Z n ω) (a : ℝ) (ha : 0 < a) :
    a * μ.real {ω | ∃ n, a ≤ Z n ω} ≤ ∫ ω, Z 0 ω ∂μ := by
  let E : ℕ → Set Ω := fun N => {ω | ∃ n, n ≤ N ∧ a ≤ Z n ω}
  have hmono : Monotone E := fun _ _ h _ ⟨n, hn, hz⟩ => ⟨n, hn.trans h, hz⟩
  have heq : {ω | ∃ n, a ≤ Z n ω} = ⋃ N, E N := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, E]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, n, le_rfl, hn⟩, fun ⟨_, n, _, hn⟩ => ⟨n, hn⟩⟩
  have hi0 : 0 ≤ ∫ ω, Z 0 ω ∂μ := integral_nonneg (hpos 0)
  have hbound : μ {ω | ∃ n, a ≤ Z n ω} ≤ ENNReal.ofReal ((∫ ω, Z 0 ω ∂μ) / a) := by
    rw [heq, hmono.measure_iUnion]
    apply iSup_le
    intro N
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (div_nonneg hi0 ha.le)).mpr
    exact (le_div_iff₀ ha).mpr (by
      simpa only [measureReal_def, mul_comm] using nonnegative_supermartingale_finite_max μ F Z hZ hpos a N)
  have hreal := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _)
    (div_nonneg hi0 ha.le)).mp hbound
  exact (mul_le_mul_of_nonneg_left hreal ha.le).trans_eq (mul_div_cancel₀ _ ha.ne')

theorem supermartingale_restrict_initial {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ)
    (hZ : Supermartingale Z F μ) (A : Set Ω) (hA : MeasurableSet[F 0] A) :
    Supermartingale Z F (μ.restrict A) := by
  apply supermartingale_of_setIntegral_succ_le hZ.adapted
    (fun n => (hZ.integrable n).integrableOn)
  intro n B hB
  rw [Measure.restrict_restrict (F.le n _ hB)]
  exact hZ.setIntegral_le (Nat.le_succ n) (hB.inter (F.mono (Nat.zero_le n) _ hA))

theorem conditional_square_noise_update {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (X B w : Ω → ℝ) (hX : Measurable[m] X) (hB : Measurable[m] B)
    (hXLp : MemLp X 2 μ) (hwLp : MemLp w 2 μ) (hTLp : MemLp (B * w) 2 μ)
    (σ : ℝ) (hwmean : μ[w | m] =ᵐ[μ] fun _ => 0)
    (hwvar : μ[(fun ω => w ω ^ 2) | m] =ᵐ[μ] fun _ => σ ^ 2) :
    μ[(fun ω => (X ω + B ω * w ω) ^ 2) | m] =ᵐ[μ]
      fun ω => X ω ^ 2 + B ω ^ 2 * σ ^ 2 := by
  let T := B * w
  have hwi : Integrable w μ := hwLp.integrable (by norm_num)
  have hTi : Integrable T μ := hTLp.integrable (by norm_num)
  have hc : Integrable (X * T) μ := memLp_one_iff_integrable.mp (hTLp.mul hXLp)
  have hTm : μ[T | m] =ᵐ[μ] fun _ => 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hB.stronglyMeasurable hTi hwi, hwmean]
      with ω ht hw
    simpa only [Pi.mul_apply, hw, mul_zero] using ht
  have hcross : μ[X * T | m] =ᵐ[μ] fun _ => 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hX.stronglyMeasurable hc hTi, hTm]
      with ω hx ht
    simpa only [Pi.mul_apply, ht, mul_zero] using hx
  have hTvar : μ[(fun ω => T ω ^ 2) | m] =ᵐ[μ] fun ω => B ω ^ 2 * σ ^ 2 := by
    have hid : (fun ω => T ω ^ 2) = (fun ω => B ω ^ 2) * (fun ω => w ω ^ 2) := by
      funext ω
      exact mul_pow _ _ _
    have hi : Integrable ((fun ω => B ω ^ 2) * (fun ω => w ω ^ 2)) μ :=
      hid ▸ hTLp.integrable_sq
    rw [hid]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left
      (hB.pow_const 2).stronglyMeasurable hi hwLp.integrable_sq, hwvar] with ω ht hw
    simpa only [Pi.mul_apply, hw] using ht
  have hid : (fun ω => (X ω + B ω * w ω) ^ 2) =
      ((fun ω => X ω ^ 2) + (2 : ℝ) • (X * T)) + (fun ω => T ω ^ 2) := by
    funext ω
    dsimp [T]
    ring
  rw [hid]
  filter_upwards [condExp_add (hXLp.integrable_sq.add (hc.const_mul 2)) hTLp.integrable_sq m,
    condExp_add hXLp.integrable_sq (hc.const_mul 2) m,
    condExp_smul (2 : ℝ) (X * T) m,
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm (hX.pow_const 2).stronglyMeasurable hXLp.integrable_sq),
    hcross, hTvar] with ω ha hb hs hx hc ht
  dsimp only [T, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply] at ha hb hs hx hc ht ⊢
  change (μ[(fun ω => 2 * (X ω * (B ω * w ω))) | m]) ω =
    2 * (μ[X * (B * w) | m]) ω at hs
  rw [hb, hs, hx, hc, ht] at ha
  simpa using ha

noncomputable def scalarInformation (S₀ : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => S₀
  | n + 1 => scalarInformation S₀ u n + u n ^ 2

noncomputable def scalarError (S₀ e₀ : ℝ) (u w : ℕ → ℝ) : ℕ → ℝ
  | 0 => e₀
  | n + 1 => (scalarInformation S₀ u n * scalarError S₀ e₀ u w n + u n * w n) /
      (scalarInformation S₀ u n + u n ^ 2)

theorem scalar_information_lower (S₀ : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    S₀ ≤ scalarInformation S₀ u n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_add_of_nonneg_right (sq_nonneg _))

theorem scalar_coefficient_bounds (S₀ S u : ℝ) (hS₀ : 0 < S₀) (hS : S₀ ≤ S) :
    |S / (S + u ^ 2)| ≤ 1 ∧ |u / (S + u ^ 2)| ≤ 1 + 1 / S₀ := by
  have hp : 0 < S := hS₀.trans_le hS
  have hD : 0 < S + u ^ 2 := by positivity
  constructor
  · rw [abs_div, abs_of_pos hp, abs_of_pos hD]
    exact (div_le_one hD).mpr (le_add_of_nonneg_right (sq_nonneg u))
  · rw [abs_div, abs_of_pos hD]
    apply (div_le_iff₀ hD).mpr
    have hu : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (|u| - 1 / 2), sq_abs u]
    have h1 : 1 ≤ S / S₀ := (le_div_iff₀ hS₀).mpr (by simpa using hS)
    calc
      |u| ≤ 1 + u ^ 2 := hu
      _ ≤ (1 + 1 / S₀) * (S + u ^ 2) := by
        have h₂ : 0 ≤ u ^ 2 / S₀ := div_nonneg (sq_nonneg _) hS₀.le
        have h₃ : 0 ≤ S := hp.le
        calc
          1 + u ^ 2 ≤ S + u ^ 2 + S / S₀ + u ^ 2 / S₀ := by nlinarith
          _ = (1 + 1 / S₀) * (S + u ^ 2) := by ring

theorem scalar_information_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (S₀ : Ω → ℝ) (hS₀ : Measurable[F 0] S₀) (u : ℕ → Ω → ℝ)
    (hu : ∀ n, Measurable[F n] (u n)) (n : ℕ) :
    Measurable[F n] (fun ω => scalarInformation (S₀ ω) (fun j => u j ω) n) := by
  induction n with
  | zero => exact hS₀
  | succ n ih => exact (ih.add ((hu n).pow_const 2)).mono (F.mono (Nat.le_succ n)) le_rfl

theorem scalar_error_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (S₀ e₀ : Ω → ℝ) (hS₀ : Measurable[F 0] S₀)
    (he₀ : Measurable[F 0] e₀) (u w : ℕ → Ω → ℝ)
    (hu : ∀ n, Measurable[F n] (u n)) (hw : ∀ n, Measurable[F (n + 1)] (w n)) (n : ℕ) :
    Measurable[F n] (fun ω => scalarError (S₀ ω) (e₀ ω) (fun j => u j ω) (fun j => w j ω) n) := by
  induction n with
  | zero => exact he₀
  | succ n ih =>
    exact ((((scalar_information_adapted F S₀ hS₀ u hu n).mul ih).mono
      (F.mono (Nat.le_succ n)) le_rfl).add
      (((hu n).mono (F.mono (Nat.le_succ n)) le_rfl).mul (hw n))).div
      (((scalar_information_adapted F S₀ hS₀ u hu n).add ((hu n).pow_const 2)).mono
        (F.mono (Nat.le_succ n)) le_rfl)

theorem scalar_error_affine (S₀ e₀ : ℝ) (u w : ℕ → ℝ) (n : ℕ) :
    scalarError S₀ e₀ u w (n + 1) =
      scalarInformation S₀ u n / (scalarInformation S₀ u n + u n ^ 2) * scalarError S₀ e₀ u w n +
        u n / (scalarInformation S₀ u n + u n ^ 2) * w n := by
  simp only [scalarError, add_div, div_mul_eq_mul_div]

theorem scalar_error_memLp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (S₀ e₀ : Ω → ℝ) (hS₀ : Measurable[F 0] S₀)
    (L : ℝ) (hL : 0 < L) (hLower : ∀ ω, L ≤ S₀ ω) (he₀Lp : MemLp e₀ 2 μ)
    (u w : ℕ → Ω → ℝ) (hu : ∀ n, Measurable[F n] (u n))
    (hw : ∀ n, MemLp (w n) 2 μ) (n : ℕ) :
    MemLp (fun ω => scalarError (S₀ ω) (e₀ ω) (fun j => u j ω) (fun j => w j ω) n) 2 μ := by
  induction n with
  | zero => exact he₀Lp
  | succ n ih =>
    let S := fun ω => scalarInformation (S₀ ω) (fun j => u j ω) n
    let A := fun ω => S ω / (S ω + u n ω ^ 2)
    let B := fun ω => u n ω / (S ω + u n ω ^ 2)
    have hS := (scalar_information_adapted F S₀ hS₀ u hu n).mono (F.le n) le_rfl
    have hu' := (hu n).mono (F.le n) le_rfl
    have hA : Measurable A := hS.div (hS.add (hu'.pow_const 2))
    have hB : Measurable B := hu'.div (hS.add (hu'.pow_const 2))
    have hALp : MemLp A ∞ μ := memLp_top_of_bound hA.aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using
        (scalar_coefficient_bounds L (S ω) (u n ω) hL ((hLower ω).trans (scalar_information_lower _ _ _))).1)
    have hBLp : MemLp B ∞ μ := memLp_top_of_bound hB.aestronglyMeasurable (1 + 1 / L)
      (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using
        (scalar_coefficient_bounds L (S ω) (u n ω) hL ((hLower ω).trans (scalar_information_lower _ _ _))).2)
    have hAe : MemLp (fun ω => A ω * scalarError (S₀ ω) (e₀ ω) (fun j => u j ω) (fun j => w j ω) n) 2 μ :=
      ih.mul hALp
    have hBw : MemLp (fun ω => B ω * w n ω) 2 μ := (hw n).mul hBLp
    have hf := hAe.add hBw
    exact MemLp.ae_eq (Eventually.of_forall fun ω => (scalar_error_affine _ _ _ _ _).symm) hf

theorem ae_le_from_subsigma_integrals {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hfm : StronglyMeasurable[m] f) (hgm : StronglyMeasurable[m] g)
    (hle : ∀ A, MeasurableSet[m] A → ∫ ω in A, f ω ∂μ ≤ ∫ ω in A, g ω ∂μ) :
    f ≤ᵐ[μ] g := by
  apply ae_le_of_ae_le_trim (hm := hm)
  apply ae_le_of_forall_setIntegral_le (Integrable.trim hm hf hfm) (Integrable.trim hm hg hgm)
  intro A hA _
  rw [← setIntegral_trim hm hfm hA, ← setIntegral_trim hm hgm hA]
  exact hle A hA

theorem nonnegative_supermartingale_conditional_max {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ)
    (hZ : Supermartingale Z F μ) (hpos : ∀ n ω, 0 ≤ Z n ω) (a : ℝ) (ha : 0 < a) :
    (fun ω => a * (μ[({ω | ∃ n, a ≤ Z n ω}).indicator (fun _ => (1 : ℝ)) | F 0]) ω)
      ≤ᵐ[μ] Z 0 := by
  let E := {ω | ∃ n, a ≤ Z n ω}
  have hE : MeasurableSet E := by
    simp only [E, Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_le measurable_const
      ((hZ.stronglyMeasurable n).measurable.mono (F.le n) le_rfl)
  have hEi : Integrable (E.indicator (fun _ => (1 : ℝ))) μ := (integrable_const 1).indicator hE
  apply ae_le_from_subsigma_integrals (F 0) μ (F.le 0) _ _
    (integrable_condExp.const_mul a) (hZ.integrable 0)
    (stronglyMeasurable_condExp.const_mul a) (hZ.stronglyMeasurable 0)
  intro A hA
  have hb := nonnegative_supermartingale_max (μ.restrict A) F Z
    (supermartingale_restrict_initial μ F Z hZ A hA) hpos a ha
  rw [integral_const_mul, setIntegral_condExp (F.le 0) hEi hA]
  have heq : (∫ ω in A, E.indicator (fun _ => (1 : ℝ)) ω ∂μ) = (μ.restrict A).real E := by
    rw [integral_indicator hE]
    simp [measureReal_def]
  rw [heq]
  exact hb

noncomputable def scalarPotential (S₀ e₀ σ : ℝ) (u w : ℕ → ℝ) (n : ℕ) : ℝ :=
  scalarError S₀ e₀ u w n ^ 2 + σ ^ 2 / scalarInformation S₀ u n

theorem scalar_potential_supermartingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (S₀ e₀ : Ω → ℝ) (hS₀ : Measurable[F 0] S₀) (he₀ : Measurable[F 0] e₀)
    (L : ℝ) (hL : 0 < L) (hLower : ∀ ω, L ≤ S₀ ω) (he₀Lp : MemLp e₀ 2 μ)
    (u w : ℕ → Ω → ℝ) (hu : ∀ n, Measurable[F n] (u n))
    (hw : ∀ n, Measurable[F (n + 1)] (w n)) (hwLp : ∀ n, MemLp (w n) 2 μ)
    (σ : ℝ) (hwmean : ∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0)
    (hwvar : ∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => σ ^ 2) :
    Supermartingale (fun n ω => scalarPotential (S₀ ω) (e₀ ω) σ
      (fun j => u j ω) (fun j => w j ω) n) F μ := by
  let S := fun n ω => scalarInformation (S₀ ω) (fun j => u j ω) n
  let e := fun n ω => scalarError (S₀ ω) (e₀ ω) (fun j => u j ω) (fun j => w j ω) n
  have hSp (n : ℕ) (ω : Ω) : 0 < S n ω :=
    hL.trans_le ((hLower ω).trans (scalar_information_lower _ _ _))
  have hSm (n : ℕ) : Measurable[F n] (S n) := scalar_information_adapted F S₀ hS₀ u hu n
  have hem (n : ℕ) : Measurable[F n] (e n) := scalar_error_adapted F S₀ e₀ hS₀ he₀ u w hu hw n
  have heLp (n : ℕ) : MemLp (e n) 2 μ :=
    scalar_error_memLp μ F S₀ e₀ hS₀ L hL hLower he₀Lp u w hu hwLp n
  have hi (n : ℕ) : Integrable (fun ω => σ ^ 2 / S n ω) μ := by
    apply (integrable_const (σ ^ 2 / L)).mono'
      ((measurable_const.div ((hSm n).mono (F.le n) le_rfl)).aestronglyMeasurable)
    apply Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg σ) (hSp n ω).le)]
    exact div_le_div_of_nonneg_left (sq_nonneg σ) hL
      ((hLower ω).trans (scalar_information_lower _ _ _))
  apply supermartingale_nat
    (fun n => (((hem n).pow_const 2).add (measurable_const.div (hSm n))).stronglyMeasurable)
    (fun n => (heLp n).integrable_sq.add (hi n))
  intro n
  let A := fun ω => S n ω / (S n ω + u n ω ^ 2)
  let B := fun ω => u n ω / (S n ω + u n ω ^ 2)
  let X := A * e n
  have hAm : Measurable[F n] A := (hSm n).div ((hSm n).add ((hu n).pow_const 2))
  have hBm : Measurable[F n] B := (hu n).div ((hSm n).add ((hu n).pow_const 2))
  have hALp : MemLp A ∞ μ := memLp_top_of_bound
    (hAm.mono (F.le n) le_rfl).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using
      (scalar_coefficient_bounds L (S n ω) (u n ω) hL
        ((hLower ω).trans (scalar_information_lower _ _ _))).1)
  have hBLp : MemLp B ∞ μ := memLp_top_of_bound
    (hBm.mono (F.le n) le_rfl).aestronglyMeasurable (1 + 1 / L)
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using
      (scalar_coefficient_bounds L (S n ω) (u n ω) hL
        ((hLower ω).trans (scalar_information_lower _ _ _))).2)
  have hXLp : MemLp X 2 μ := (heLp n).mul hALp
  have hTLp : MemLp (B * w n) 2 μ := (hwLp n).mul hBLp
  have hstep := conditional_square_noise_update (F n) μ (F.le n) X B (w n)
    (hAm.mul (hem n)) hBm hXLp (hwLp n) hTLp σ (hwmean n) (hwvar n)
  have hfun : (fun ω => e (n + 1) ω ^ 2) = (fun ω => (X ω + B ω * w n ω) ^ 2) := by
    funext ω
    rw [show e (n + 1) ω = X ω + B ω * w n ω from scalar_error_affine _ _ _ _ _]
  have hInvm : Measurable[F n] (fun ω => σ ^ 2 / S (n + 1) ω) :=
    measurable_const.div ((hSm n).add ((hu n).pow_const 2))
  have hInv := condExp_of_stronglyMeasurable (F.le n) hInvm.stronglyMeasurable (hi (n + 1))
  have hmean := condExp_add (heLp (n + 1)).integrable_sq (hi (n + 1)) (F n)
  rw [hfun] at hmean
  filter_upwards [hmean, hstep] with ω hm hs
  change (μ[(fun x => e (n + 1) x ^ 2) + (fun x => σ ^ 2 / S (n + 1) x) | F n]) ω ≤ _
  rw [hfun, hm]
  change (μ[(fun x => (X x + B x * w n x) ^ 2) | F n]) ω +
    (μ[(fun x => σ ^ 2 / S (n + 1) x) | F n]) ω ≤ _
  rw [hs, hInv]
  change (S n ω / (S n ω + u n ω ^ 2) * e n ω) ^ 2 +
    (u n ω / (S n ω + u n ω ^ 2)) ^ 2 * σ ^ 2 + σ ^ 2 / (S n ω + u n ω ^ 2) ≤ _
  simpa only [div_mul_eq_mul_div] using scalar_potential_drift (S n ω) (e n ω) (u n ω) σ (hSp n ω)

theorem scalar_conditional_exit_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (S₀ e₀ : Ω → ℝ) (hS₀ : Measurable[F 0] S₀) (he₀ : Measurable[F 0] e₀)
    (L : ℝ) (hL : 0 < L) (hLower : ∀ ω, L ≤ S₀ ω) (he₀Lp : MemLp e₀ 2 μ)
    (u w : ℕ → Ω → ℝ) (hu : ∀ n, Measurable[F n] (u n))
    (hw : ∀ n, Measurable[F (n + 1)] (w n)) (hwLp : ∀ n, MemLp (w n) 2 μ)
    (σ : ℝ) (hwmean : ∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0)
    (hwvar : ∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => σ ^ 2)
    (δ : ℝ) (hδ : 0 < δ) :
    μ[({ω | ∃ n, δ ≤ |scalarError (S₀ ω) (e₀ ω) (fun j => u j ω) (fun j => w j ω) n|}).indicator
      (fun _ => (1 : ℝ)) | F 0] ≤ᵐ[μ] fun ω => (e₀ ω ^ 2 + σ ^ 2 / S₀ ω) / δ ^ 2 := by
  let e := fun n ω => scalarError (S₀ ω) (e₀ ω) (fun j => u j ω) (fun j => w j ω) n
  let Z := fun n ω => scalarPotential (S₀ ω) (e₀ ω) σ (fun j => u j ω) (fun j => w j ω) n
  let E := {ω | ∃ n, δ ≤ |e n ω|}
  let A := {ω | ∃ n, δ ^ 2 ≤ Z n ω}
  have hZ := scalar_potential_supermartingale μ F S₀ e₀ hS₀ he₀ L hL hLower he₀Lp
    u w hu hw hwLp σ hwmean hwvar
  have hpos (n : ℕ) (ω : Ω) : 0 ≤ Z n ω := add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _)
    (hL.trans_le ((hLower ω).trans (scalar_information_lower _ _ _))).le)
  have hEm : MeasurableSet E := by
    simp only [E, Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((scalar_error_adapted F S₀ e₀ hS₀ he₀ u w hu hw n).mono (F.le n) le_rfl))
  have hAm : MeasurableSet A := by
    simp only [A, Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_le measurable_const
      ((hZ.stronglyMeasurable n).measurable.mono (F.le n) le_rfl)
  have hEA : E ⊆ A := by
    rintro ω ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hsq : δ ^ 2 ≤ e n ω ^ 2 := by nlinarith [sq_nonneg (|e n ω| - δ), sq_abs (e n ω)]
    exact hsq.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _)
      (hL.trans_le ((hLower ω).trans (scalar_information_lower _ _ _))).le))
  have hmono := condExp_mono (μ := μ) (m := F 0) ((integrable_const (1 : ℝ)).indicator hEm)
    ((integrable_const (1 : ℝ)).indicator hAm)
    (Eventually.of_forall fun ω => Set.indicator_le_indicator_of_subset hEA zero_le_one ω)
  filter_upwards [hmono, nonnegative_supermartingale_conditional_max μ F Z hZ hpos
    (δ ^ 2) (sq_pos_of_pos hδ)] with ω hm hb
  apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
  simpa only [mul_comm, Z, scalarPotential, scalarError, scalarInformation] using
    (mul_le_mul_of_nonneg_left hm (sq_nonneg δ)).trans hb

noncomputable def laterFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (M : ℕ) : Filtration ℕ mΩ where
  seq n := F (M + n)
  mono' := fun _ _ h => F.mono (Nat.add_le_add_left h M)
  le' := fun n => F.le (M + n)

theorem supermartingale_later {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ)
    (hZ : Supermartingale Z F μ) (M : ℕ) :
    Supermartingale (fun n => Z (M + n)) (laterFiltration F M) μ := by
  exact ⟨fun n => hZ.stronglyMeasurable (M + n),
    (fun _ _ h => hZ.condExp_ae_le (Nat.add_le_add_left h M)), fun n => hZ.integrable (M + n)⟩

theorem scalar_conditional_exit_after {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ)
    (S₀ e₀ : Ω → ℝ) (hS₀ : Measurable[F 0] S₀) (he₀ : Measurable[F 0] e₀)
    (L : ℝ) (hL : 0 < L) (hLower : ∀ ω, L ≤ S₀ ω) (he₀Lp : MemLp e₀ 2 μ)
    (u w : ℕ → Ω → ℝ) (hu : ∀ n, Measurable[F n] (u n))
    (hw : ∀ n, Measurable[F (n + 1)] (w n)) (hwLp : ∀ n, MemLp (w n) 2 μ)
    (σ : ℝ) (hwmean : ∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0)
    (hwvar : ∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => σ ^ 2)
    (δ : ℝ) (hδ : 0 < δ) (M : ℕ) :
    μ[({ω | ∃ n, M ≤ n ∧ δ ≤ |scalarError (S₀ ω) (e₀ ω)
      (fun j => u j ω) (fun j => w j ω) n|}).indicator (fun _ => (1 : ℝ)) | F M] ≤ᵐ[μ]
      fun ω => scalarPotential (S₀ ω) (e₀ ω) σ (fun j => u j ω) (fun j => w j ω) M / δ ^ 2 := by
  let e := fun n ω => scalarError (S₀ ω) (e₀ ω) (fun j => u j ω) (fun j => w j ω) n
  let Z := fun n ω => scalarPotential (S₀ ω) (e₀ ω) σ (fun j => u j ω) (fun j => w j ω) n
  let E := {ω | ∃ n, M ≤ n ∧ δ ≤ |e n ω|}
  let A := {ω | ∃ n, δ ^ 2 ≤ Z (M + n) ω}
  have hZ := scalar_potential_supermartingale μ F S₀ e₀ hS₀ he₀ L hL hLower he₀Lp
    u w hu hw hwLp σ hwmean hwvar
  have hpos (n : ℕ) (ω : Ω) : 0 ≤ Z n ω := add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _)
    (hL.trans_le ((hLower ω).trans (scalar_information_lower _ _ _))).le)
  have hEm : MeasurableSet E := by
    simp only [E, Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro n
    by_cases hn : M ≤ n
    · simpa only [hn, true_and] using measurableSet_le (measurable_const (a := δ))
        (continuous_abs.measurable.comp
          ((scalar_error_adapted F S₀ e₀ hS₀ he₀ u w hu hw n).mono (F.le n) le_rfl))
    · simp [hn]
  have hAm : MeasurableSet A := by
    simp only [A, Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_le measurable_const
      ((hZ.stronglyMeasurable (M + n)).measurable.mono (F.le (M + n)) le_rfl)
  have hEA : E ⊆ A := by
    rintro ω ⟨n, hn, he⟩
    refine ⟨n - M, ?_⟩
    rw [Nat.add_sub_of_le hn]
    have hs : δ ^ 2 ≤ e n ω ^ 2 := by
      nlinarith [sq_nonneg (|e n ω| - δ), sq_abs (e n ω)]
    exact hs.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _)
      (hL.trans_le ((hLower ω).trans (scalar_information_lower _ _ _))).le))
  have hmono := condExp_mono (μ := μ) (m := F M) ((integrable_const (1 : ℝ)).indicator hEm)
    ((integrable_const (1 : ℝ)).indicator hAm)
    (Eventually.of_forall fun ω => Set.indicator_le_indicator_of_subset hEA zero_le_one ω)
  have hv := nonnegative_supermartingale_conditional_max μ (laterFiltration F M)
    (fun n => Z (M + n)) (supermartingale_later μ F Z hZ M) (fun n => hpos (M + n))
    (δ ^ 2) (sq_pos_of_pos hδ)
  filter_upwards [hmono, hv] with ω hm hb
  apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
  simpa only [laterFiltration, Nat.add_zero, mul_comm] using
    (mul_le_mul_of_nonneg_left hm (sq_nonneg δ)).trans hb

end Paper002
