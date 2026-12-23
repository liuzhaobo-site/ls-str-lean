import Paper.SourceRecordMatrix
import Paper.AnalyticSchurUniform
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial MeasureTheory GramCov.RLS
open scoped BigOperators

/-- A.5 for the original analytic transfer and a family of arbitrary positive circle measures: the same constant works for every time and every nonnegative weak regularization. -/
theorem analytic_inverse_all_times [mCircle : MeasurableSpace Circle] [BorelSpace Circle] (m k : ℕ) (T : Fin m→ℂ→ℂ) (R : ℝ)
    (hR : 1<R) (hT : ∀i,DifferentiableOn ℂ (T i) (Metric.ball 0 R)) :
    ∃K : ℝ,0<K ∧
      ∀(M0 : Matrix (Fin m⊕Fin (k+1)) (Fin m⊕Fin (k+1)) ℝ)
        (reference : ℕ→Fin m⊕Fin (k+1)→ℝ) (L Hb K0 : ℝ)
        (Z0 : Matrix (Fin m) (Fin (k+1)) ℝ),
      0<L→Hb≤L/2→
      (M0-L • (1:Matrix (Fin m⊕Fin (k+1)) (Fin m⊕Fin (k+1)) ℝ)).PosSemidef→
      ‖euclideanOperator Z0‖≤K0*L→
      ∀(a : ℕ→ℝ) (ha : ∀t,0≤a t)
        (μ : ℕ→Measure Circle) (hμ : ∀t,IsFiniteMeasure (μ t))
        (Wμ Ew : ℕ→GramCov.RLS.Mat (k+1))
        (Cμ Ec : ℕ→Matrix (Fin m) (Fin (k+1)) ℝ),
      let B:=fun t : ℕ=>M0+(t:ℝ) • strongProjection (Fin m) (Fin (k+1))+
        (∑j∈Finset.range t,Matrix.vecMulVec (reference j) (reference j))+a t • weakProjection (Fin m) (Fin (k+1))
      (∀t,(Wμ t).map (algebraMap ℝ ℂ)=measuredGram (μ t) (fun z : Circle=>(z:ℂ)))→
      (∀t,(Cμ t).map (algebraMap ℝ ℂ)=measuredCross (μ t) (fun z : Circle=>(z:ℂ)) T)→
      (∀t,(B t).toBlocks₂₂=Wμ t+a t • (1:GramCov.RLS.Mat (k+1))+Ew t)→
      (∀t,(B t).toBlocks₁₂=Cμ t+Z0+Ec t)→
      (∀t,‖euclideanOperator (Ew t)‖+‖euclideanOperator (Ec t)‖≤Hb)→
      ∀t,‖euclideanOperator (strongProjection (Fin m) (Fin (k+1))*(B t)⁻¹)‖≤(K+K0)/(L+t) := by
  obtain ⟨K,hK,hApply⟩:=GramCov.analytic_filter_schur_uniform (d:=k+1) T R hR hT
  refine ⟨K+1,by positivity,?_⟩
  intro M0 reference L Hb K0 Z0 hL hHb hPrior hZ a ha μ hμ Wμ Ew Cμ Ec
  dsimp only
  intro hWmap hCmap hWeak hCross hBoundary t
  let B:=M0+(t:ℝ) • strongProjection (Fin m) (Fin (k+1))+
    (∑j∈Finset.range t,Matrix.vecMulVec (reference j) (reference j))+a t • weakProjection (Fin m) (Fin (k+1))
  have hScalar : (L • (1:Matrix (Fin m⊕Fin (k+1)) (Fin m⊕Fin (k+1)) ℝ)).IsHermitian:=by
    ext i j
    simp [Matrix.conjTranspose,Matrix.smul_apply,Matrix.one_apply,eq_comm]
  have hMH : M0.IsHermitian:=by simpa only [sub_add_cancel] using hPrior.1.add hScalar
  have hMsym : M0ᵀ=M0:=by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hMH.eq
  have hblock:=symmetric_source_information_blocks m (k+1) M0 hMsym reference t (a t)
  change Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₁₂ᵀ B.toBlocks₂₂=B at hblock
  letI : IsFiniteMeasure (μ t):=hμ t
  have hnorm (z : Circle) : ‖(z:ℂ)‖≤1:=by simp only [Circle.norm_coe,le_refl]
  have hz : Measurable (fun z : Circle=>(z:ℂ)):=
    @Continuous.measurable Circle ℂ _ mCircle inferInstance _ _ inferInstance (fun z : Circle=>(z:ℂ)) continuous_subtype_val
  have hh:=hApply (μ t) (fun z : Circle=>(z:ℂ)) hz hnorm B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₂
    (Wμ t) (Ew t) (Cμ t) Z0 (Ec t) M0 reference t L (a t) Hb K0 hL (ha t) hHb hPrior hblock
    (hWeak t) (hCross t) (hBoundary t) hZ (hWmap t) (hCmap t)
  rw [hblock] at hh
  exact hh.trans (div_le_div_of_nonneg_right (by linarith : K+K0≤K+1+K0)
    (by have hn : 0≤(t:ℝ):=Nat.cast_nonneg t;linarith : 0≤L+t))

end GramCov.RecordMeasure
