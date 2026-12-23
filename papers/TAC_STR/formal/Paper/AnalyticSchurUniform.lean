import Paper.AnalyticSchur

set_option autoImplicit false
namespace GramCov
open Matrix MeasureTheory
open scoped BigOperators

theorem analytic_circle_uniform_bound {m : ℕ} (T : Fin m → ℂ → ℂ) (R : ℝ)
    (hR : 1 < R) (hT : ∀ s, DifferentiableOn ℂ (T s) (Metric.ball 0 R)) :
    ∃ r B : ℝ, 1 < r ∧ r < R ∧ 0 ≤ B ∧
      ∀ s ζ, ζ ∈ Metric.sphere (0:ℂ) r → ‖T s ζ‖ ≤ B := by
  let r := (1+R)/2
  have hr : 1 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hc : ContinuousOn (fun z => fun s => T s z) (Metric.sphere (0:ℂ) r) := by
    exact continuousOn_pi.mpr (fun s => (hT s).continuousOn.mono (Metric.sphere_subset_ball hrR))
  obtain ⟨B, hB⟩ := (isCompact_sphere (0:ℂ) r).exists_bound_of_continuousOn hc
  refine ⟨r, max B 0, hr, hrR, le_max_right _ _, ?_⟩
  intro s ζ hζ
  exact (norm_le_pi_norm (fun s => T s ζ) s).trans ((hB ζ hζ).trans (le_max_left _ _))

set_option maxHeartbeats 800000 in
theorem analytic_filter_schur_uniform {m d : ℕ} (T : Fin m → ℂ → ℂ) (R : ℝ)
    (hR : 1 < R) (hT : ∀ s, DifferentiableOn ℂ (T s) (Metric.ball 0 R)) :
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
          (K+K₀)/(L+(time:ℝ)) := by
  obtain ⟨r, B, hr, hrR, hB, hTB⟩ := analytic_circle_uniform_bound T R hR hT
  let Kreg := Real.sqrt ((m:ℝ)*(d:ℝ)) *
    (r * (B * ((((d+1:ℕ):ℝ)*r^d*2^d)/(r-1)^d)))
  have hKreg : 0 ≤ Kreg := by
    dsimp [Kreg]
    have hr0 : 0 ≤ r := by linarith
    have hr1 : 0 ≤ r-1 := by linarith
    positivity
  refine ⟨1+2*Kreg+1/2, by positivity, ?_⟩
  intro Ω _ _ μ _ z hzm hz G C W W₀ E C₀ Z D M₀ v time L a H K₀
    hL ha hH hM hblock hWdef hCdef hE hZ hmapW hmapC
  have hh := analytic_filter_schur_bound_positive_scale μ z hzm hz T R r B hr hrR hT hB hTB
    G C W W₀ E C₀ Z D M₀ v time L a H K₀ hL ha hH hM hblock hWdef hCdef hE hZ hmapW hmapC
  convert hh using 1 <;> dsimp [Kreg] <;> ring

end GramCov
