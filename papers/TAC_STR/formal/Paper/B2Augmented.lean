import Paper.B2Annihilator
import Paper.OuterSource

set_option autoImplicit false
namespace GramCov.SourceWeak
open Polynomial Matrix MeasureTheory RLS
open scoped BigOperators MatrixOrder Matrix.Norms.Operator

noncomputable def predictiveAugmentationMatrix (d : ℕ) (f : Fin d → ℝ) :
    Matrix (Fin (d+1)) (Fin d) ℝ := fun i j => Fin.cases (-f j) (fun k => (1:Matrix (Fin d) (Fin d) ℝ) k j) i

/-- The one augmented innovation comparison uses exactly the actual vector (phi,-f dot phi), up to fixed row order. -/
theorem predictive_augmentation_action (d : ℕ) (f x : Fin d → ℝ) :
    predictiveAugmentationMatrix d f*ᵥx=Fin.cons (-(f ⬝ᵥx)) x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [predictiveAugmentationMatrix,Matrix.mulVec,dotProduct,Finset.sum_neg_distrib]
  · change ((1:Matrix (Fin d) (Fin d) ℝ)*ᵥx) j=x j
    rw [Matrix.one_mulVec]

/-- The complete augmentation has a genuine Euclidean operator bound on the original error ball. -/
theorem predictive_augmentation_norm_bound (d : ℕ) (f : Fin d → ℝ) :
    ‖euclideanOperator (predictiveAugmentationMatrix d f)‖≤1+‖WithLp.toLp 2 f‖ := by
  apply (euclideanOperator (predictiveAugmentationMatrix d f)).opNorm_le_bound (by positivity)
  intro x
  let v : Fin d → ℝ := WithLp.ofLp x
  have hv : WithLp.toLp 2 v=x := WithLp.toLp_ofLp 2 x
  have hact : euclideanOperator (predictiveAugmentationMatrix d f) x=
      WithLp.toLp 2 (Fin.cons (-(f ⬝ᵥv)) v : Fin (d+1) → ℝ) := by
    rw [← hv,euclidean_operator_apply,predictive_augmentation_action]
  have hnf : ‖WithLp.toLp 2 f‖^2=∑ i,f i^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ i,‖f i‖^2)=(∑ i,f i^2)
    simp only [Real.norm_eq_abs,sq_abs]
  have hnv : ‖x‖^2=∑ i,v i^2 := by
    rw [← hv,EuclideanSpace.norm_sq_eq]
    change (∑ i,‖v i‖^2)=(∑ i,v i^2)
    simp only [Real.norm_eq_abs,sq_abs]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f v
  change (f ⬝ᵥv)^2≤(∑ i,f i^2)*(∑ i,v i^2) at hCS
  rw [← hnf,← hnv] at hCS
  have hns : ‖WithLp.toLp 2 (Fin.cons (-(f ⬝ᵥv)) v : Fin (d+1) → ℝ)‖^2=(f ⬝ᵥv)^2+‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,hnv]
    change (∑ i,‖(Fin.cons (-(f ⬝ᵥv)) v : Fin (d+1) → ℝ) i‖^2)=(f ⬝ᵥv)^2+∑ i,v i^2
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Real.norm_eq_abs,sq_abs,neg_sq]
  rw [hact]
  have hn0 : 0≤‖WithLp.toLp 2 (Fin.cons (-(f ⬝ᵥv)) v : Fin (d+1) → ℝ)‖ := norm_nonneg _
  have hb0 : 0≤(1+‖WithLp.toLp 2 f‖)*‖x‖ := by positivity
  nlinarith [norm_nonneg (WithLp.toLp 2 f),norm_nonneg x]

/-- Predictability of the actual error gives every entry of the augmented matrix. -/
theorem predictive_augmentation_predictable {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (d : ℕ) (f : Ω → Fin d → ℝ)
    (hf : ∀ j,StronglyMeasurable[mΩ] (fun ω => f ω j)) (i : Fin (d+1)) (j : Fin d) :
    StronglyMeasurable[mΩ] (fun ω => predictiveAugmentationMatrix d (f ω) i j) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · exact (hf j).neg
  · exact stronglyMeasurable_const

/-- The augmented ideal response and its augmented coefficient columns are the same actual linear transform. -/
theorem actual_augmented_affine_innovation (d b : ℕ) (f m : Fin d → ℝ)
    (C : Matrix (Fin d) (Fin b) ℝ) (W : Fin b → ℝ) :
    predictiveAugmentationMatrix d f*ᵥm+
      (predictiveAugmentationMatrix d f*C)*ᵥW=
      Fin.cons (-(f ⬝ᵥ(m+C*ᵥW))) (m+C*ᵥW) := by
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_add,predictive_augmentation_action]

/-- Actual augmented bounds follow from actual error, reference and noise coefficient bounds. -/
theorem actual_augmented_uniform_bounds (d b : ℕ) (δ D M : ℝ)
    (hδ : 0≤δ) (hD : 0≤D) (hM : 0≤M) (f m : Fin d → ℝ)
    (C : Matrix (Fin d) (Fin b) ℝ) (hf : ‖WithLp.toLp 2 f‖≤δ)
    (hm : ‖WithLp.toLp 2 m‖≤D) (hC : ‖euclideanOperator C‖≤M) :
    ‖WithLp.toLp 2 (predictiveAugmentationMatrix d f*ᵥm)‖≤(1+δ)*D ∧
      ‖euclideanOperator (predictiveAugmentationMatrix d f*C)‖≤(1+δ)*M := by
  have hA : ‖euclideanOperator (predictiveAugmentationMatrix d f)‖≤1+δ :=
    (predictive_augmentation_norm_bound d f).trans (by linarith)
  constructor
  · rw [← euclidean_operator_apply]
    exact ((euclideanOperator (predictiveAugmentationMatrix d f)).le_opNorm _).trans
      (mul_le_mul hA hm (norm_nonneg _) (by positivity))
  · rw [euclidean_operator_mul]
    exact ContinuousLinearMap.opNorm_comp_le _ _ |>.trans
      (mul_le_mul hA hC (norm_nonneg _) (by positivity))

/-- The actual augmented mean and noise coefficient matrices retain delayed predictability. -/
theorem actual_augmented_predictable {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (d b : ℕ) (f m : Ω → Fin d → ℝ) (C : Ω → Matrix (Fin d) (Fin b) ℝ)
    (hf : ∀ i,StronglyMeasurable[mΩ] (fun ω => f ω i))
    (hm : ∀ i,StronglyMeasurable[mΩ] (fun ω => m ω i))
    (hC : ∀ i j,StronglyMeasurable[mΩ] (fun ω => C ω i j)) :
    (∀ i,StronglyMeasurable[mΩ] (fun ω => (predictiveAugmentationMatrix d (f ω)*ᵥm ω) i)) ∧
    ∀ i j,StronglyMeasurable[mΩ] (fun ω => (predictiveAugmentationMatrix d (f ω)*C ω) i j) := by
  constructor
  · intro i
    change StronglyMeasurable[mΩ] (fun ω => ∑ j,predictiveAugmentationMatrix d (f ω) i j*m ω j)
    exact Finset.stronglyMeasurable_fun_sum Finset.univ (fun j _ =>
      (predictive_augmentation_predictable mΩ d f hf i j).mul (hm j))
  · intro i j
    change StronglyMeasurable[mΩ] (fun ω => ∑ k,predictiveAugmentationMatrix d (f ω) i k*C ω k j)
    exact Finset.stronglyMeasurable_fun_sum Finset.univ (fun k _ =>
      (predictive_augmentation_predictable mΩ d f hf i k).mul (hC k j))

noncomputable def frozenComparisonNoise (p q d : ℕ) (A B : ℝ[X])
    (T : (Fin d → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (f : Fin d → ℝ) :
    Matrix (Fin d) (Fin (p+q-1)) ℝ :=
  ((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'ᵀ*
    chronologicalMatrix (rawNoiseMatrix (p+q-1) p q
      (A+outputIncrement p (T f).1) (B+Polynomial.ofFn q (T f).2))

noncomputable def frozenComparisonReference (p q d : ℕ) (A B : ℝ[X])
    (T : (Fin d → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (R : Signal) (n : ℤ) : Fin d → ℝ :=
  ((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'ᵀ*ᵥ
    (fun a => polynomialFilter (rawReferencePolynomial p q A B a) R n)

/-- One augmented conditional comparison for the actual source C(f) and initially known m_t, with constants fixed before the probability model. -/
theorem actual_frozen_augmented_comparison_constants (p q d : ℕ) (A B : ℝ[X])
    (T : (Fin d → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (δ Mref s K σ2 : ℝ) (hδ : 0≤δ) (href : 0≤Mref) (hs : 2<s) (hK : 0≤K) (hσ : 0<σ2) :
    ∃ c : ℝ,0<c ∧ ∀ η : ℝ,0<η → ∃ E : ℝ,0≤E ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ mΩ) (hTropp : NormalizedMatrixLowerBound μ ℱ (d+1))
      (W : ℕ → Ω → Vec (p+q-1)) (hW : ∀ n,StronglyMeasurable[ℱ (n+1)] (W n))
      (R : ℤ → Ω → ℝ) (hR : ∀ j : ℤ,StronglyMeasurable[ℱ 0] (R j))
      (hRb : ∀ ω j,|R j ω|≤Mref) (time : ℕ → ℤ)
      (e : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (he : ∀ n,StronglyMeasurable[ℱ n] (e n))
      (hMoment : ∀ n,Paper002.positiveConditionalMoment (ℱ n) μ
        (fun ω => ENNReal.ofReal (innovationSize (W n ω)^s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K)
      (hmean : ∀ n i,μ[fun ω => W n ω i | ℱ n] =ᵐ[μ] fun _ => 0)
      (hcov : ∀ n i j,μ[fun ω => W n ω i*W n ω j | ℱ n] =ᵐ[μ]
        fun _ => σ2*(1:Mat (p+q-1)) i j),
      let f := fun n ω => WithLp.ofLp (boundedErrorExtension δ (e n ω))
      let m := fun n ω => frozenComparisonReference p q d A B T (fun j => R j ω) (time n)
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
  let Γ := ((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'
  let TE : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)) :=
    T.comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
  obtain ⟨D,hD,hDb⟩ := coordinate_reference_uniform_bound p q Γ A B Mref href
  obtain ⟨M,hM,hMb⟩ := actual_frozen_noise_uniform_bound (p+q-1) p q Γ A B TE δ hδ
  let U := max ((1+δ)*D) ((1+δ)*M)
  have hU : 0≤U := (mul_nonneg (by linarith) hD.le).trans (le_max_left _ _)
  obtain ⟨c,hc,hcomp⟩ := source_outer_comparison_constants (d+1) (p+q-1) U s K σ2 hU hs hK hσ
  refine ⟨c,hc,?_⟩
  intro η hη
  obtain ⟨E,hE,hprob⟩ := hcomp η hη
  refine ⟨E,hE,?_⟩
  intro Ω mΩ μ hμ ℱ hTropp W hW R hR hRb time e he hMoment hmean hcov
  let f : ℕ → Ω → Fin d → ℝ := fun n ω => WithLp.ofLp (boundedErrorExtension δ (e n ω))
  let m : ℕ → Ω → Vec d := fun n ω => frozenComparisonReference p q d A B T (fun j => R j ω) (time n)
  let C : ℕ → Ω → Matrix (Fin d) (Fin (p+q-1)) ℝ := fun n ω => frozenComparisonNoise p q d A B T (f n ω)
  let v : ℕ → Ω → Vec (d+1) := fun n ω => predictiveAugmentationMatrix d (f n ω)*ᵥm n ω
  let F : ℕ → Ω → Matrix (Fin (d+1)) (Fin (p+q-1)) ℝ := fun n ω => predictiveAugmentationMatrix d (f n ω)*C n ω
  have hfext (n : ℕ) : StronglyMeasurable[ℱ n] (fun ω => boundedErrorExtension δ (e n ω)) :=
    bounded_error_extension_predictable (ℱ n) δ (e n) (he n)
  have hf (n : ℕ) (i : Fin d) : StronglyMeasurable[ℱ n] (fun ω => f n ω i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp_stronglyMeasurable (hfext n)
  have hm (n : ℕ) (i : Fin d) : StronglyMeasurable[ℱ n] (fun ω => m n ω i) :=
    (coordinate_reference_initially_known (ℱ 0) p q Γ A B R hR (time n) i).mono (ℱ.mono (Nat.zero_le n))
  have hC (n : ℕ) (i : Fin d) (j : Fin (p+q-1)) : StronglyMeasurable[ℱ n] (fun ω => C n ω i j) :=
    actual_frozen_noise_predictable (ℱ n) (p+q-1) p q Γ A B TE
      (fun ω => boundedErrorExtension δ (e n ω)) (hfext n) i j
  have hv (n : ℕ) (i : Fin (d+1)) : StronglyMeasurable[ℱ n] (fun ω => v n ω i) :=
    (actual_augmented_predictable (ℱ n) d (p+q-1) (f n) (m n) (C n) (hf n) (hm n) (hC n)).1 i
  have hF (n : ℕ) (i : Fin (d+1)) (j : Fin (p+q-1)) : StronglyMeasurable[ℱ n] (fun ω => F n ω i j) :=
    (actual_augmented_predictable (ℱ n) d (p+q-1) (f n) (m n) (C n) (hf n) (hm n) (hC n)).2 i j
  have hbounds (n : ℕ) (ω : Ω) : innovationSize (v n ω)≤U ∧ ‖euclideanOperator (F n ω)‖≤U := by
    have hfe : ‖WithLp.toLp 2 (f n ω)‖≤δ := by
      simpa only [f,WithLp.toLp_ofLp] using bounded_error_extension_bound δ hδ (e n ω)
    have hme : ‖WithLp.toLp 2 (m n ω)‖≤D := hDb (fun j => R j ω) (hRb ω) (time n)
    have hCe : ‖euclideanOperator (C n ω)‖≤M := hMb (boundedErrorExtension δ (e n ω))
      (bounded_error_extension_bound δ hδ (e n ω))
    have hh := actual_augmented_uniform_bounds d (p+q-1) δ D M hδ hD.le hM.le
      (f n ω) (m n ω) (C n ω) hfe hme hCe
    exact ⟨hh.1.trans (le_max_left _ _),hh.2.trans (le_max_right _ _)⟩
  have hp := hprob μ ℱ hTropp W hW v F hv hF (fun n ω => (hbounds n ω).1)
    (fun n ω => (hbounds n ω).2) hMoment hmean hcov
  have haction (j : ℕ) (ω : Ω) : v j ω+F j ω*ᵥW j ω=
      Fin.cons (-(f j ω ⬝ᵥ(m j ω+C j ω*ᵥW j ω))) (m j ω+C j ω*ᵥW j ω) :=
    actual_augmented_affine_innovation d (p+q-1) (f j ω) (m j ω) (C j ω) (W j ω)
  simp_rw [haction] at hp
  exact hp

end GramCov.SourceWeak
