import Paper.TroppApplication
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
namespace GramCov.LiteratureTropp
open Matrix RLS MeasureTheory Filter
open scoped GramCov MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology

noncomputable def countingFiltration : Filtration ℕ (inferInstance : MeasurableSpace ℕ) :=
  Filtration.const ℕ _ le_rfl

noncomputable def negativeIdentity (_n : ℕ) (ω : ℕ) : Mat 1 :=
  (-(ω : ℝ)) • 1

theorem scalar_identity_exp (a : ℝ) :
    NormedSpace.exp ℝ (a • (1 : Mat 1)) = Real.exp a • (1 : Mat 1) := by
  simpa only [Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ] using
    (NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := Mat 1) a).symm

theorem negative_identity_exp_integrable (θ : ℝ) (hθ : 0 < θ) (i j : Fin 1) :
    Integrable (fun ω : ℕ => NormedSpace.exp ℝ (θ • negativeIdentity 0 ω) i j)
      Measure.count := by
  have hsum : Summable (fun n : ℕ => Real.exp (-θ) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
  apply integrable_count_iff.mpr
  convert hsum using 1
  funext ω
  have hij : i = j := Subsingleton.elim _ _
  simp only [negativeIdentity, smul_smul, scalar_identity_exp, Matrix.smul_apply,
    Matrix.one_apply, hij, if_true, smul_eq_mul, mul_one, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem negative_identity_hermitian (n ω : ℕ) :
    (negativeIdentity n ω).IsHermitian := by
  exact IsSelfAdjoint.smul (IsSelfAdjoint.all _) (show IsSelfAdjoint (1 : Mat 1) by simp)

theorem negative_identity_measurable (n : ℕ) :
    StronglyMeasurable (negativeIdentity n) := by
  exact (measurable_of_countable _).stronglyMeasurable

theorem counting_tropp_schema_false :
    ¬ TroppLemma21 (Measure.count : Measure ℕ) countingFiltration 1 := by
  intro h
  have hs := h negativeIdentity negativeIdentity id
    (fun n => negative_identity_measurable n)
    (fun n => negative_identity_measurable n)
    negative_identity_hermitian negative_identity_hermitian
    (fun θ hθ => hθ.le)
    (fun n θ hθ i j => negative_identity_exp_integrable θ hθ i j)
  have hlog : ∀ n : ℕ, ∀ θ : ℝ, 0 < θ → ∀ᵐ ω ∂(Measure.count : Measure ℕ),
      CFC.log (conditionalMatrix (countingFiltration n) Measure.count
        (fun ω => NormedSpace.exp ℝ (θ • negativeIdentity n ω)) ω) ≤
      θ • negativeIdentity n ω := by
    intro n θ hθ
    letI : SigmaFinite (Measure.count.trim (countingFiltration.le n)) := by
      change SigmaFinite (Measure.count.trim le_rfl)
      rw [trim_eq_self]
      infer_instance
    have hcond : conditionalMatrix (countingFiltration n) Measure.count
        (fun ω => NormedSpace.exp ℝ (θ • negativeIdentity n ω)) =
        fun ω => NormedSpace.exp ℝ (θ • negativeIdentity n ω) := by
      funext ω
      ext i j
      apply congrFun (condExp_of_stronglyMeasurable le_rfl
        ((measurable_of_countable _).stronglyMeasurable)
        (negative_identity_exp_integrable θ hθ i j)) ω
    rw [hcond]
    apply Eventually.of_forall
    intro ω
    exact le_of_eq (CFC.log_exp _
      (IsSelfAdjoint.smul (IsSelfAdjoint.all θ) (negative_identity_hermitian n ω)))
  have hsuper := hs hlog 1 zero_lt_one
  have hi := hsuper.integrable 0
  have he : troppTraceProcess negativeIdentity negativeIdentity id 1 0 =
      fun _ : ℕ => (1 : ℝ) := by
    funext ω
    simp [troppTraceProcess, troppExponent]
  rw [he] at hi
  simpa [integrable_const_iff, isFiniteMeasure_iff, Measure.count_univ] using hi

end GramCov.LiteratureTropp
