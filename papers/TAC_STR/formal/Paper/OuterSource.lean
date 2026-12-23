import Paper.OuterApplication
import Paper.EuclideanOperator
import LegacyPaper002.PositiveMomentTools

set_option autoImplicit false
namespace GramCov
open Matrix RLS MeasureTheory Filter
open scoped MatrixOrder Matrix.Norms.Operator ProbabilityTheory BigOperators Topology ENNReal

local instance sourceRectangularMeasurableSpace (d b : ℕ) :
    MeasurableSpace (Matrix (Fin d) (Fin b) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin d → Fin b → ℝ))
local instance sourceRectangularBorelSpace (d b : ℕ) :
    BorelSpace (Matrix (Fin d) (Fin b) ℝ) :=
  inferInstanceAs (BorelSpace (Fin d → Fin b → ℝ))

theorem positive_conditional_bound_sets {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable X) (K : ℝ≥0∞)
    (hbound : Paper002.positiveConditionalMoment m μ X ≤ᵐ[μ] fun _ => K)
    (S : Set Ω) (hS : MeasurableSet[m] S) :
    (∫⁻ ω in S, X ω ∂μ) ≤ K*μ S := by
  rw [← Paper002.positive_moment_set_integral m μ hm X hX S hS]
  calc
    _ ≤ ∫⁻ _ in S, K ∂μ := lintegral_mono_ae (ae_restrict_of_ae hbound)
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]

theorem euclidean_coordinate_bound {d : ℕ} (v : Vec d) (i : Fin d) :
    ‖v i‖ ≤ innovationSize v := by
  exact PiLp.norm_apply_le (WithLp.toLp 2 v) i

theorem euclidean_coordinate_vector_norm {b : ℕ} (j : Fin b) :
    innovationSize (Pi.single j (1:ℝ)) = 1 := by
  simpa only [innovationSize,EuclideanSpace.toLp_single,norm_one] using
    EuclideanSpace.norm_single j (1:ℝ)

theorem euclidean_matrix_entry_bound {d b : ℕ}
    (F : Matrix (Fin d) (Fin b) ℝ) (i : Fin d) (j : Fin b) :
    ‖F i j‖ ≤ ‖euclideanOperator F‖ := by
  let e : Vec b := Pi.single j 1
  have he : (F *ᵥ e) i=F i j := by simp [e]
  calc
    _ = ‖(F *ᵥ e) i‖ := by rw [he]
    _ ≤ innovationSize (F *ᵥ e) := euclidean_coordinate_bound _ i
    _ = ‖euclideanOperator F (WithLp.toLp 2 e)‖ := by rw [euclidean_operator_apply]; rfl
    _ ≤ ‖euclideanOperator F‖*innovationSize e := (euclideanOperator F).le_opNorm _
    _ = _ := by rw [show innovationSize e=1 from euclidean_coordinate_vector_norm j,mul_one]

theorem augmented_innovation_lower_at_cutoff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {d b : ℕ} (hd : 0<d)
    (hTropp : NormalizedMatrixLowerBound μ ℱ d) (W : ℕ → Ω → Vec b)
    (hW : ∀ n, StronglyMeasurable[ℱ (n+1)] (W n))
    (C : ℕ → Ω → Matrix (Fin d) (Fin (b+1)) ℝ)
    (hC : ∀ n i j, StronglyMeasurable[ℱ n] (fun ω => C n ω i j))
    (B : ℝ) (hB : 0≤B) (hCb : ∀ n ω i j, ‖C n ω i j‖≤B)
    (s K σ2 : ℝ) (hs : 2<s) (hK : 0≤K) (hσ : 0<σ2)
    (hset : ∀ n S, MeasurableSet[ℱ n] S →
      (∫⁻ ω in S, ENNReal.ofReal (innovationSize (W n ω)^s) ∂μ) ≤ ENNReal.ofReal K*μ S)
    (hmean : ∀ n i, μ[fun ω => W n ω i | ℱ n] =ᵐ[μ] fun _ => 0)
    (hcov : ∀ n i j, μ[fun ω => W n ω i*W n ω j | ℱ n] =ᵐ[μ]
      fun _ => σ2*(1:Mat b) i j)
    (T : ℝ) (hT : 1≤T) (hcut : (2*T^(2-s))*K≤(min 1 σ2)/2)
    (η : ℝ) (hη : 0<η) :
      (fun _ => 1-η) ≤ᵐ[μ]
        μ[({ω | ∀ n, ((1-Real.exp (-1))*((min 1 σ2)/2)) •
          (∑ j ∈ Finset.range n, C j ω*(C j ω)ᵀ)
          -(∑ j ∈ Finset.range n, C j ω*innovationOuter (W j ω)*(C j ω)ᵀ) ≤
          (innovationMatrixBound d b B T*matrixLowerRadius d η) • (1:Mat d)}.indicator (fun _ => (1:ℝ))) | ℱ 0] := by
  classical
  let Z : ℕ → Ω → Mat d := fun n ω => C n ω*truncatedInnovation T (W n ω)*(C n ω)ᵀ
  let X : ℕ → Ω → Mat d := fun n ω => C n ω*innovationOuter (W n ω)*(C n ω)ᵀ
  let G : ℕ → Ω → Mat d := fun n ω => C n ω*(C n ω)ᵀ
  have hWm (n : ℕ) : Measurable (W n) := ((hW n).mono (ℱ.le (n+1))).measurable
  have hCm (n : ℕ) : Measurable (C n) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact ((hC n i j).mono (ℱ.le n)).measurable
  have hZa (n : ℕ) : StronglyMeasurable[ℱ (n+1)] (Z n) := by
    letI : MeasurableSpace Ω := ℱ (n+1)
    have hCC : Measurable (C n) := by
      apply measurable_pi_iff.mpr
      intro i
      apply measurable_pi_iff.mpr
      intro j
      exact ((hC n i j).mono (ℱ.mono (Nat.le_succ n))).measurable
    exact (measurable_matrix_conjugate (C n) (fun ω => truncatedInnovation T (W n ω))
      hCC (innovation_matrices_measurable (W n) (hW n).measurable T).2.2).stronglyMeasurable
  have hXm (n : ℕ) : Measurable (X n) :=
    measurable_matrix_conjugate (C n) (fun ω => innovationOuter (W n ω)) (hCm n)
      (innovation_matrices_measurable (W n) (hWm n) T).1
  have hGm (n : ℕ) : Measurable (G n) := by
    have hm := measurable_matrix_conjugate (C n) (fun _ => (1:Mat (b+1))) (hCm n) measurable_const
    simpa only [Matrix.mul_one] using hm
  have hCE (n : ℕ) : ∀ᵐ ω ∂μ, ((min 1 σ2)/2) • G n ω≤conditionalMatrix (ℱ n) μ (Z n) ω := by
    have hM := nonnegative_conditional_bound_of_set_lintegrals (ℱ n) μ (ℱ.le n)
      (fun ω => innovationSize (W n ω)^s) ((innovation_size_measurable (W n) (hWm n)).pow_const s)
      (fun ω => Real.rpow_nonneg (norm_nonneg _) s) K hK (hset n)
    exact conditional_truncated_conjugate_lower (ℱ n) μ (ℱ.le n) (W n) (hWm n)
      (C n) (hC n) B hB (hCb n) T s K σ2 hT hs hM.1 hM.2 (hmean n) (hcov n) hcut
  exact bounded_matrix_comparison_probability μ ℱ hd hTropp Z X G hZa hXm hGm
    (innovationMatrixBound d b B T) (innovation_matrix_bound_positive d b B T)
    (fun n ω => (conjugate_truncated_innovation_bound T B (C n ω) (hCb n ω) (W n ω)).1)
    (fun n ω => (conjugate_truncated_innovation_bound T B (C n ω) (hCb n ω) (W n ω)).2)
    (fun n ω => matrix_conjugate_mono (C n ω) _ _ (truncated_innovation_le_outer T (W n ω)))
    ((min 1 σ2)/2) hCE η hη


-- Constants are chosen before the probability space and the processes.
-- Thus their permitted dependence is enforced by the actual complete type.
theorem source_outer_comparison_constants (d b : ℕ) (M s K σ2 : ℝ)
    (hM : 0≤M) (hs : 2<s) (hK : 0≤K) (hσ : 0<σ2) :
    ∃ c : ℝ, 0<c ∧ ∀ η : ℝ, 0<η → ∃ R : ℝ, 0≤R ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ mΩ) (hTropp : NormalizedMatrixLowerBound μ ℱ d)
      (W : ℕ → Ω → Vec b) (hW : ∀ n, StronglyMeasurable[ℱ (n+1)] (W n))
      (v : ℕ → Ω → Vec d) (F : ℕ → Ω → Matrix (Fin d) (Fin b) ℝ)
      (hv : ∀ n i, StronglyMeasurable[ℱ n] (fun ω => v n ω i))
      (hF : ∀ n i j, StronglyMeasurable[ℱ n] (fun ω => F n ω i j))
      (hvb : ∀ n ω, innovationSize (v n ω)≤M)
      (hFb : ∀ n ω, ‖euclideanOperator (F n ω)‖≤M)
      (hMoment : ∀ n, Paper002.positiveConditionalMoment (ℱ n) μ
        (fun ω => ENNReal.ofReal (innovationSize (W n ω)^s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K)
      (hmean : ∀ n i, μ[fun ω => W n ω i | ℱ n] =ᵐ[μ] fun _ => 0)
      (hcov : ∀ n i j, μ[fun ω => W n ω i*W n ω j | ℱ n] =ᵐ[μ]
        fun _ => σ2*(1:Mat b) i j),
      (fun _ => 1-η) ≤ᵐ[μ]
        μ[({ω | ∀ n, c •
          (∑ j ∈ Finset.range n, (vecMulVec (v j ω) (v j ω) + F j ω*(F j ω)ᵀ))
          -(∑ j ∈ Finset.range n,
            vecMulVec (v j ω + F j ω *ᵥ W j ω) (v j ω + F j ω *ᵥ W j ω)) ≤
          R • (1:Mat d)}.indicator (fun _ => (1:ℝ))) | ℱ 0] := by
  classical
  obtain ⟨T,hT,hcut⟩ := exists_innovation_cutoff s K σ2 hs hσ
  let c : ℝ := (1-Real.exp (-1))*((min 1 σ2)/2)
  refine ⟨c,outer_comparison_constant_positive σ2 hσ,?_⟩
  intro η hη
  by_cases hd : 0<d
  · by_cases hη1 : η<1
    · let R : ℝ := innovationMatrixBound d b M T*matrixLowerRadius d η
      have hR : 0≤R := mul_nonneg (innovation_matrix_bound_positive d b M T).le
        (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) hη.le)
      refine ⟨R,hR,?_⟩
      intro Ω mΩ μ hμ ℱ hTropp W hW v F hv hF hvb hFb hMoment hmean hcov
      let C : ℕ → Ω → Matrix (Fin d) (Fin (b+1)) ℝ :=
        fun n ω => affineInnovationCoefficients (v n ω) (F n ω)
      have hC (n : ℕ) (i : Fin d) (j : Fin (b+1)) :
          StronglyMeasurable[ℱ n] (fun ω => C n ω i j) := by
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [C,affineInnovationCoefficients,Fin.cons_zero] using hv n i
        · simpa only [C,affineInnovationCoefficients,Fin.cons_succ] using hF n i j
      have hCb (n : ℕ) (ω : Ω) (i : Fin d) (j : Fin (b+1)) : ‖C n ω i j‖≤M := by
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [C,affineInnovationCoefficients,Fin.cons_zero] using
            (euclidean_coordinate_bound (v n ω) i).trans (hvb n ω)
        · simpa only [C,affineInnovationCoefficients,Fin.cons_succ] using
            (euclidean_matrix_entry_bound (F n ω) i j).trans (hFb n ω)
      have hset (n : ℕ) (S : Set Ω) (hS : MeasurableSet[ℱ n] S) :
          (∫⁻ ω in S, ENNReal.ofReal (innovationSize (W n ω)^s) ∂μ) ≤
            ENNReal.ofReal K*μ S := by
        apply positive_conditional_bound_sets (ℱ n) μ (ℱ.le n)
          (fun ω => ENNReal.ofReal (innovationSize (W n ω)^s))
        · exact ((innovation_size_measurable (W n)
            ((hW n).mono (ℱ.le (n+1))).measurable).pow_const s).ennreal_ofReal
        · exact hMoment n
        · exact hS
      have hprob := augmented_innovation_lower_at_cutoff μ ℱ hd hTropp W hW C hC
        M hM hCb s K σ2 hs hK hσ hset hmean hcov T hT hcut η hη
      simpa only [C,innovationOuter,matrix_conjugate_outer,affine_innovation_action,affine_innovation_gram] using hprob
    · refine ⟨0,le_rfl,?_⟩
      intro Ω mΩ μ hμ ℱ hTropp W hW v F hv hF hvb hFb hMoment hmean hcov
      have hηge : 1≤η := le_of_not_gt hη1
      have hlow : (fun _ : Ω => 1-η) ≤ᵐ[μ] (fun _ => (0:ℝ)) :=
        ae_of_all μ (fun _ => show 1-η≤(0:ℝ) by linarith)
      refine Filter.EventuallyLE.trans hlow (condExp_nonneg ?_)
      exact ae_of_all μ (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  · have hd0 : d=0 := Nat.eq_zero_of_not_pos hd
    subst d
    refine ⟨0,le_rfl,?_⟩
    intro Ω mΩ μ hμ ℱ hTropp W hW v F hv hF hvb hFb hMoment hmean hcov
    have hGood : {ω | ∀ n, c •
          (∑ j ∈ Finset.range n, (vecMulVec (v j ω) (v j ω) + F j ω*(F j ω)ᵀ))
          -(∑ j ∈ Finset.range n,
            vecMulVec (v j ω + F j ω *ᵥ W j ω) (v j ω + F j ω *ᵥ W j ω)) ≤
          (0:ℝ) • (1:Mat 0)} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_univ,iff_true]
      intro n
      exact le_of_eq (Subsingleton.elim _ _)
    rw [hGood]
    simp only [Set.indicator_univ,condExp_const (ℱ.le 0)]
    exact ae_of_all μ (fun _ => show 1-η≤(1:ℝ) by linarith)

end GramCov
