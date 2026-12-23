import Paper.B2StableInverse
import Paper.B2WhitenedCoordinates
import Paper.AnalyticSchurUniform

set_option autoImplicit false
namespace GramCov.SourceWeak
open Polynomial Matrix RLS
open scoped BigOperators Topology

/-- The true denominator, rather than an assumed analytic transfer, gives a common disk beyond one for every finite numerator row. -/
theorem minimum_phase_rational_vector_analytic (m : ℕ) (Bc : ℝ[X]) (P : Fin m → ℝ[X])
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z Bc≠0) :
    ∃ R : ℝ,1<R ∧ ∀ i : Fin m,DifferentiableOn ℂ
      (fun z : ℂ=>Polynomial.aeval z (P i)/Polynomial.aeval z Bc) (Metric.ball 0 R) := by
  obtain ⟨R,hR,hzero⟩ := minimum_phase_larger_disk Bc hmin
  refine ⟨R,hR,?_⟩
  intro i
  apply (P i).differentiableOn_aeval.div Bc.differentiableOn_aeval
  intro z hz
  have hz' : ‖z‖<R := by simpa only [Metric.mem_ball,dist_zero_right] using hz
  exact hzero z hz'.le

noncomputable def sourceWhitenedTransferNumerator (p q m : ℕ) (D : ℝ[X])
    (S : Vec m →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (W : Mat m) (i : Fin m) : ℝ[X] :=
  let β:=Wᵀ*ᵥ(Pi.single i (1:ℝ))
  Polynomial.ofFn q (S β).2-D*(X*Polynomial.ofFn m β)

noncomputable def sourceWhitenedTransfer (p q m : ℕ) (D Bc : ℝ[X])
    (S : Vec m →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (W : Mat m) (i : Fin m) (z : ℂ) : ℂ :=
  Polynomial.aeval z (sourceWhitenedTransferNumerator p q m D S W i)/Polynomial.aeval z Bc

/-- The actual complete Gamma's strong transfer is rational and analytic on one disk strictly larger than the unit disk. -/
theorem source_whitened_transfer_analytic (p q m : ℕ) (D Bc B : ℝ[X])
    (hFB : B=D*Bc) (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (S : Vec m →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (W : Mat m) :
    ∃ R : ℝ,1<R ∧ ∀ i : Fin m,DifferentiableOn ℂ
      (sourceWhitenedTransfer p q m D Bc S W i) (Metric.ball 0 R) := by
  exact minimum_phase_rational_vector_analytic m Bc (sourceWhitenedTransferNumerator p q m D S W)
    (factored_minimum_phase B D Bc hFB hmin).2

/-- The actual rational transfer selected by the true complete Gamma supplies the source analytic premise and hence one inverse constant independent of the prior condition number. Actual record moment representations and boundary hypotheses remain explicit source hypotheses of A.5. -/
theorem source_whitened_rational_inverse_uniform (p q m d : ℕ) (D Bc B : ℝ[X])
    (hFB : B=D*Bc) (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (S : Vec m →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (Wwhite : Mat m) :
    let T:=sourceWhitenedTransfer p q m D Bc S Wwhite
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {Ω : Type*} [Nonempty Ω] [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsFiniteMeasure μ] (z : Ω → ℂ) (_ : Measurable z)
        (_ : ∀ x, ‖z x‖ ≤ 1)
        (G : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin d) ℝ)
        (W W₀ E : Matrix (Fin d) (Fin d) ℝ) (C₀ Z D : Matrix (Fin m) (Fin d) ℝ)
        (M₀ : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) ℝ)
        (v : ℕ → Fin m ⊕ Fin d → ℝ) (time : ℕ) (L a H K₀ : ℝ),
        0 < L → 0 ≤ a → H ≤ L/2 →
        (M₀-L • (1:Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) ℝ)).PosSemidef →
        Matrix.fromBlocks G C Cᵀ W = M₀+(time:ℝ) • strongProjection (Fin m) (Fin d) +
          (∑ j ∈ Finset.range time, Matrix.vecMulVec (v j) (v j))+a • weakProjection (Fin m) (Fin d) →
        W = W₀+a • (1:Matrix (Fin d) (Fin d) ℝ)+E → C = C₀+Z+D →
        ‖euclideanOperator E‖+‖euclideanOperator D‖ ≤ H →
        ‖euclideanOperator Z‖ ≤ K₀*L →
        W₀.map (algebraMap ℝ ℂ) = measuredGram μ z →
        C₀.map (algebraMap ℝ ℂ) = measuredCross μ z T →
        ‖euclideanOperator (strongProjection (Fin m) (Fin d) * (Matrix.fromBlocks G C Cᵀ W)⁻¹)‖ ≤
          (K+K₀)/(L+(time:ℝ))  := by
  dsimp only
  obtain ⟨R,hR,hT⟩:=source_whitened_transfer_analytic p q m D Bc B hFB hmin S Wwhite
  exact GramCov.analytic_filter_schur_uniform (sourceWhitenedTransfer p q m D Bc S Wwhite) R hR hT

/-- The actual complete coordinate map after whitening is exactly the original map with the strong preimages S W^T; the weak physical columns are unchanged. -/
theorem whitened_coordinate_preimages (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : Vec m →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (W : Mat m) :
    fullCoordinateMap p q m k Ac Bc (S.comp (Matrix.toLin' Wᵀ))=
      (fullCoordinateMap p q m k Ac Bc S).comp
        (Matrix.toLin' (strongWhiteningBlock m (k+1) W)) := by
  ext f a
  simp only [fullCoordinateMap,LinearMap.comp_apply,Matrix.toLin'_apply,
    strong_whitening_block_mulVec]
  rfl

end GramCov.SourceWeak
