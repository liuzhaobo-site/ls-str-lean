import Paper.ReferenceFiltration
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace GramCov.ZeroReference
open RLS Matrix MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory
open scoped BigOperators

noncomputable def truth : Vec 2 := ![1,(1:ℝ)/2]
noncomputable def estimate : Vec 2 := ![1,0]
noncomputable def initial (S : Mat 2) : ClosedState 0 1 :=
  ((estimate,S),(0,0))

theorem zero_input (s : ClosedState 0 1) (he : s.1.1=estimate) (hu : s.2.2=0) :
    closedInput 0 1 s 0=0 := by
  rw [closedInput,closed_regressor_dot,he]
  simp [estimate,hu]

theorem zero_regressor (s : ClosedState 0 1) (he : s.1.1=estimate) (hu : s.2.2=0) :
    closedPhi 0 1 s 0=0 := by
  rw [closedPhi,zero_input s he hu]
  simp only [closedRegressor,Fin.append_left_nil]
  ext i
  fin_cases i <;> simp [hu]

theorem zero_reference_invariant (S : Mat 2) (w : ℕ → ℝ) (n : ℕ) :
    (closedRun 0 1 truth (initial S) (fun _ => 0) w n).1=(estimate,S) ∧
    (closedRun 0 1 truth (initial S) (fun _ => 0) w n).2.2=0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    let s := closedRun 0 1 truth (initial S) (fun _ => 0) w n
    have he : s.1.1=estimate := congrArg Prod.fst ih.1
    have hS : s.1.2=S := congrArg Prod.snd ih.1
    have hu : s.2.2=0 := ih.2
    have hi := zero_input s he hu
    have hp := zero_regressor s he hu
    constructor
    · change (update s.1.2 s.1.1 (closedPhi 0 1 s 0) _,
        informationNext s.1.2 (closedPhi 0 1 s 0))=(estimate,S)
      simp [hp,he,hS,update,informationNext,leverage]
    · change pushHistory (closedInput 0 1 s 0) s.2.2=0
      rw [hi,hu]
      ext j
      cases j <;> rfl

theorem zero_reference_actual_identities (S : Mat 2) (w : ℕ → ℝ) (n : ℕ) :
    closedTrajectory 0 1 truth (initial S) (fun _ => 0) w n=0 ∧
    closedInput 0 1 (closedRun 0 1 truth (initial S) (fun _ => 0) w n) 0=0 ∧
    (closedRun 0 1 truth (initial S) (fun _ => 0) w n).1.1=estimate ∧
    (closedRun 0 1 truth (initial S) (fun _ => 0) w (n+1)).2.1 0=w n := by
  have h := zero_reference_invariant S w n
  have he := congrArg Prod.fst h.1
  have hp := zero_regressor _ he h.2
  have ht : closedTrajectory 0 1 truth (initial S) (fun _ => 0) w n=0 := hp
  refine ⟨ht,zero_input _ he h.2,he,?_⟩
  rw [closed_output_equation,ht]
  simp

theorem zero_reference_residual_energy (S : Mat 2) (w : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, closedResidual 0 1 truth (initial S) (fun _ => 0) w j^2)=0 := by
  apply Finset.sum_eq_zero
  intro j hj
  rw [closedResidual,(zero_reference_actual_identities S w j).1]
  simp

theorem wrong_estimate : estimate≠truth := by
  intro h
  have hh := congrFun h 1
  norm_num [estimate,truth] at hh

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

theorem plant_degree :
    (1 + Polynomial.C (1 / 2 : ℝ) * Polynomial.X).degree = 1 := by
  have h := Polynomial.degree_linear (b := (1 : ℝ)) (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  simpa only [Polynomial.C_1, add_comm] using h

theorem minimum_phase (z : ℂ) (hz : ‖z‖ ≤ 1) :
    1 + (1 / 2 : ℂ) * z ≠ 0 := by
  intro h
  have heq : z = -2 := by
    calc
      z = 2 * (1 + (1 / 2 : ℂ) * z) - 2 := by ring
      _ = -2 := by rw [h]; ring
  rw [heq] at hz
  norm_num at hz

theorem actual_example_complete {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : ℕ → Ω → ℝ)
    (hw : ∀ n, Measurable (w n)) (hi : iIndepFun w μ)
    (σ : ℝ) (hσ : σ ≠ 0) (hlaw : ∀ n, μ.map (w n)=fairSigns σ)
    (P₀ : Mat 2) (hP : P₀.PosDef) :
    let F := fullReferenceFiltration (fun _ _ => 0) w (fun _ => measurable_const) hw
    0 < σ^2 ∧ (2:ℝ)<4 ∧
    (1+Polynomial.C (1/2:ℝ)*Polynomial.X).degree=1 ∧
    (∀ z:ℂ, ‖z‖≤1 → 1+(1/2:ℂ)*z≠0) ∧
    (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) ∧
    (∀ n, μ[(fun ω => w n ω^2) | F n] =ᵐ[μ] fun _ => σ^2) ∧
    (∀ᵐ ω ∂μ, ∀ n, μ[(fun x => |w n x|^(4:ℕ)) | F n] ω=σ^4) ∧
    (∀ ω n,
      closedInput 0 1 (closedRun 0 1 truth (initial P₀⁻¹) (fun _ => 0) (fun j => w j ω) n) 0=0 ∧
      closedTrajectory 0 1 truth (initial P₀⁻¹) (fun _ => 0) (fun j => w j ω) n=0 ∧
      (closedRun 0 1 truth (initial P₀⁻¹) (fun _ => 0) (fun j => w j ω) n).1.1=estimate ∧
      (closedRun 0 1 truth (initial P₀⁻¹) (fun _ => 0) (fun j => w j ω) (n+1)).2.1 0=w n ω ∧
      closedGain 0 1 (closedRun 0 1 truth (initial P₀⁻¹) (fun _ => 0) (fun j => w j ω) n)≠0 ∧
      ((closedRun 0 1 truth (initial P₀⁻¹) (fun _ => 0) (fun j => w j ω) n).1.2)⁻¹=P₀ ∧
      (∑ j ∈ Finset.range n,closedResidual 0 1 truth (initial P₀⁻¹) (fun _ => 0) (fun k => w k ω) j^2)=0 ∧
      (closedRun 0 1 truth (initial P₀⁻¹) (fun _ => 0) (fun j => w j ω) n).1.1≠truth) := by
  intro F
  obtain ⟨hI,hI2,hI4,hm,hv,h4⟩ := fair_noise_conditions μ w hw hi σ hlaw
  refine ⟨sq_pos_of_ne_zero hσ,by norm_num,plant_degree,minimum_phase,hm,hv,
    ae_all_iff.mpr h4,?_⟩
  intro ω n
  obtain ⟨hp,hu,he,hy⟩ := zero_reference_actual_identities P₀⁻¹ (fun j => w j ω) n
  refine ⟨hu,hp,he,hy,?_,?_,zero_reference_residual_energy _ _ _,?_⟩
  · rw [closedGain,he]
    norm_num [estimate]
  · have hs := congrArg Prod.snd (zero_reference_invariant P₀⁻¹ (fun j => w j ω) n).1
    rw [hs]
    letI := hP.isUnit.invertible
    exact Matrix.inv_inv_of_invertible P₀
  · rw [he]
    exact wrong_estimate

end GramCov.ZeroReference
