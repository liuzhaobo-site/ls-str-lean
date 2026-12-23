import LegacyPaper002.Example
import LegacyPaper002.ReferenceFiltration
import Mathlib.Probability.ConditionalExpectation

set_option autoImplicit false

namespace Paper002

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory

noncomputable def fairSigns (σ : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac σ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-σ)

theorem fair_signs_support {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Ω → ℝ) (hw : Measurable w) (σ : ℝ) (hlaw : μ.map w = fairSigns σ) :
    ∀ᵐ ω ∂μ, w ω = σ ∨ w ω = -σ := by
  have hm : MeasurableSet {x : ℝ | x = σ ∨ x = -σ} :=
    (measurableSet_eq_fun measurable_id measurable_const).union
      (measurableSet_eq_fun measurable_id measurable_const)
  apply (ae_map_iff hw.aemeasurable hm).mp
  rw [hlaw, fairSigns, ae_add_measure_iff]
  constructor
  · exact Measure.ae_smul_measure (by simp) _
  · exact Measure.ae_smul_measure (by simp) _

theorem fair_signs_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Ω → ℝ) (hw : Measurable w) (σ : ℝ) (hlaw : μ.map w = fairSigns σ) :
    ∫ ω, w ω ∂μ = 0 := by
  have hmap := integral_map (μ := μ) hw.aemeasurable (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
  rw [← hmap, hlaw, fairSigns]
  have h₁ : Integrable (fun x : ℝ => x) ((1 / 2 : ℝ≥0∞) • Measure.dirac σ) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h₂ : Integrable (fun x : ℝ => x) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-σ)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [integral_add_measure h₁ h₂, integral_smul_measure, integral_smul_measure]
  simp

theorem independent_innovation_past {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (w : ℕ → Ω → ℝ) (hw : ∀ n, Measurable (w n))
    (hi : iIndepFun w μ) (n : ℕ) :
    Indep (MeasurableSpace.comap (w n) (borel ℝ))
      (fullReferenceFiltration (fun _ _ => 0) w (fun _ => measurable_const) hw n) μ := by
  have hd : Disjoint ({n} : Set ℕ) (Set.Iio n) := by
    simp
  have h := indep_iSup_of_disjoint (fun j => (hw j).comap_le) hi.iIndep hd
  simpa [fullReferenceFiltration, MeasurableSpace.comap_const] using h

theorem fair_noise_conditions {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : ℕ → Ω → ℝ)
    (hw : ∀ n, Measurable (w n)) (hi : iIndepFun w μ)
    (σ : ℝ) (hlaw : ∀ n, μ.map (w n) = fairSigns σ) :
    let ℱ := fullReferenceFiltration (fun _ _ => 0) w (fun _ => measurable_const) hw
    (∀ n, Integrable (w n) μ) ∧
    (∀ n, Integrable (fun ω => w n ω ^ 2) μ) ∧
    (∀ n, Integrable (fun ω => |w n ω| ^ (4 : ℕ)) μ) ∧
    (∀ n, μ[w n | ℱ n] =ᵐ[μ] fun _ => 0) ∧
    (∀ n, μ[(fun ω => w n ω ^ 2) | ℱ n] =ᵐ[μ] fun _ => σ ^ 2) ∧
    (∀ n, μ[(fun ω => |w n ω| ^ (4 : ℕ)) | ℱ n] =ᵐ[μ] fun _ => σ ^ 4) := by
  let ℱ := fullReferenceFiltration (fun _ _ => 0) w (fun _ => measurable_const) hw
  have hs (n : ℕ) := fair_signs_support μ (w n) (hw n) σ (hlaw n)
  have hsquare (n : ℕ) : (fun ω => w n ω ^ 2) =ᵐ[μ] fun _ => σ ^ 2 := by
    filter_upwards [hs n] with ω h
    rcases h with h | h <;> rw [h] <;> ring
  have hfour (n : ℕ) : (fun ω => |w n ω| ^ (4 : ℕ)) =ᵐ[μ] fun _ => σ ^ 4 := by
    filter_upwards [hs n] with ω h
    rcases h with h | h <;> rw [h] <;>
      simp only [abs_neg, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    apply (integrable_const |σ|).mono' (hw n).aestronglyMeasurable
    filter_upwards [hs n] with ω h
    rcases h with h | h <;> simp [h]
  · intro n
    exact (integrable_const (σ ^ 2)).congr (hsquare n).symm
  · intro n
    exact (integrable_const (σ ^ 4)).congr (hfour n).symm
  · intro n
    have h := condExp_indep_eq (hw n).comap_le (ℱ.le n)
      (show StronglyMeasurable[MeasurableSpace.comap (w n) (borel ℝ)] (w n) from
        Measurable.stronglyMeasurable (Measurable.of_comap_le le_rfl))
      (independent_innovation_past μ w hw hi n)
    simpa only [fair_signs_integral μ (w n) (hw n) σ (hlaw n)] using h
  · intro n
    exact (condExp_congr_ae (hsquare n)).trans (Filter.EventuallyEq.of_eq (condExp_const (ℱ.le n) _))
  · intro n
    exact (condExp_congr_ae (hfour n)).trans (Filter.EventuallyEq.of_eq (condExp_const (ℱ.le n) _))

theorem example_plant_degree :
    (1 + Polynomial.C (1 / 2 : ℝ) * Polynomial.X).degree = 1 := by
  have h := Polynomial.degree_linear (b := (1 : ℝ)) (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  simpa only [Polynomial.C_1, add_comm] using h

theorem example_complete {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : ℕ → Ω → ℝ)
    (hw : ∀ n, Measurable (w n)) (hi : iIndepFun w μ)
    (σ : ℝ) (hσ : σ ≠ 0) (hlaw : ∀ n, μ.map (w n) = fairSigns σ)
    (P₀ : Mat 2) (hP : P₀.PosDef) :
    let ℱ := fullReferenceFiltration (fun _ _ => 0) w (fun _ => measurable_const) hw
    0 < σ ^ 2 ∧ (2 : ℝ) < 4 ∧
    (1 + Polynomial.C (1 / 2 : ℝ) * Polynomial.X).degree = 1 ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → 1 + (1 / 2 : ℂ) * z ≠ 0) ∧
    (∀ n, Integrable (w n) μ) ∧
    (∀ n, Integrable (fun ω => w n ω ^ 2) μ) ∧
    (∀ n, Integrable (fun ω => |w n ω| ^ (4 : ℕ)) μ) ∧
    (∀ n, μ[w n | ℱ n] =ᵐ[μ] fun _ => 0) ∧
    (∀ n, μ[(fun ω => w n ω ^ 2) | ℱ n] =ᵐ[μ] fun _ => σ ^ 2) ∧
    (∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ n, μ[(fun x => |w n x| ^ (4 : ℕ)) | ℱ n] ω ≤ K) ∧
    (∀ ω n,
      exampleInput (exampleRun P₀ (fun j => w j ω) n) = 0 ∧
      exampleRegressor (exampleRun P₀ (fun j => w j ω) n) = 0 ∧
      (exampleRun P₀ (fun j => w j ω) n).estimate = exampleEstimate ∧
      (exampleRun P₀ (fun j => w j ω) (n + 1)).output = w n ω ∧
      (exampleRun P₀ (fun j => w j ω) n).estimate 0 ≠ 0 ∧
      (exampleRun P₀ (fun j => w j ω) n).information⁻¹ = P₀ ∧
      (∑ j ∈ Finset.range n,
        (exampleTruth ⬝ᵥ exampleRegressor (exampleRun P₀ (fun k => w k ω) j)) ^ 2) = 0 ∧
      (exampleRun P₀ (fun j => w j ω) n).estimate ≠ exampleTruth) := by
  let ℱ := fullReferenceFiltration (fun _ _ => 0) w (fun _ => measurable_const) hw
  obtain ⟨hint, hsquareint, hfourint, hmean, hvariance, hfour⟩ := fair_noise_conditions μ w hw hi σ hlaw
  refine ⟨sq_pos_of_ne_zero hσ, by norm_num, example_plant_degree,
    example_minimum_phase, hint, hsquareint, hfourint, hmean, hvariance, ?_, ?_⟩
  · have hfourall : ∀ᵐ ω ∂μ, ∀ n,
        μ[(fun x => |w n x| ^ (4 : ℕ)) | ℱ n] ω = σ ^ 4 := ae_all_iff.mpr hfour
    filter_upwards [hfourall] with ω hω
    exact ⟨σ ^ 4, fun n => (hω n).le⟩
  · intro ω n
    obtain ⟨hu, hφ, hy, he⟩ := example_identities P₀ hP (fun j => w j ω) n
    refine ⟨hu, hφ, he, hy, example_gain_nonzero P₀ hP _ n,
      example_covariance P₀ hP _ n, example_residual_zero P₀ hP _ n, ?_⟩
    rw [he]
    exact example_wrong_estimate

end Paper002
