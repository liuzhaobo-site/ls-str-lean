import Paper.SourceAnalyticInverseFamily
import Paper.SourceGramFiniteness
import Paper.OuterSource
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial MeasureTheory GramCov.RLS
open scoped BigOperators
theorem analytic_inverse_all_positive_measures [mCircle : MeasurableSpace Circle] [BorelSpace Circle] (m k : ℕ) (T : Fin m→ℂ→ℂ) (R : ℝ)
    (hR : 1<R) (hT : ∀i,DifferentiableOn ℂ (T i) (Metric.ball 0 R)) :
    ∃K : ℝ,0<K ∧
      ∀(M0 : Matrix (Fin m⊕Fin (k+1)) (Fin m⊕Fin (k+1)) ℝ)
        (reference : ℕ→Fin m⊕Fin (k+1)→ℝ) (L Hb K0 : ℝ)
        (Z0 : Matrix (Fin m) (Fin (k+1)) ℝ),
      0<L→Hb≤L/2→
      (M0-L • (1:Matrix (Fin m⊕Fin (k+1)) (Fin m⊕Fin (k+1)) ℝ)).PosSemidef→
      ‖euclideanOperator Z0‖≤K0*L→
      ∀(a : ℕ→ℝ) (ha : ∀t,0≤a t)
        (μ : ℕ→Measure Circle)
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
  obtain ⟨K,hK,hApply⟩:=analytic_inverse_all_times m k T R hR hT
  refine ⟨K,hK,?_⟩
  intro M0 reference L Hb K0 Z0 hL hHb hPrior hZ a ha μ Wμ Ew Cμ Ec
  dsimp only
  intro hWmap hCmap hWeak hCross hBoundary
  have hFinite (t : ℕ) : IsFiniteMeasure (μ t):=by
    have hM00 : L≤M0 (Sum.inr (0:Fin (k+1))) (Sum.inr (0:Fin (k+1))):=by
      have hh:=hPrior.2 (Pi.single (Sum.inr (0:Fin (k+1))) (1:ℝ))
      simpa [star_trivial,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply] using hh
    have hweakActual:=source_information_weak_block m (k+1) M0 reference t (a t)
    have hactual:=congrFun (congrFun hweakActual (0:Fin (k+1))) (0:Fin (k+1))
    have hsource:=congrFun (congrFun (hWeak t) (0:Fin (k+1))) (0:Fin (k+1))
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,
      Matrix.one_apply,if_true,smul_eq_mul,mul_one] at hactual hsource
    have hentry : Ew t 0 0≤‖euclideanOperator (Ew t)‖:=by
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using GramCov.euclidean_matrix_entry_bound (Ew t) 0 0)
    have herror : Ew t 0 0≤L/2:=by
      have hh:=hBoundary t
      linarith only [hentry,hh,hHb,norm_nonneg (euclideanOperator (Ec t))]
    have hs : 0≤∑j∈Finset.range t,reference j (Sum.inr (0:Fin (k+1)))*reference j (Sum.inr (0:Fin (k+1))):=
      Finset.sum_nonneg (fun j hj=>mul_self_nonneg _)
    have hpos : 0<Wμ t 0 0:=by
      have hh:=hactual.symm.trans hsource
      dsimp only [Matrix.toBlocks₂₂,Matrix.of_apply] at hh
      linarith only [hh,hM00,herror,hs,hL]
    exact positive_zeroth_gram_implies_finite (μ t) (fun z : Circle=>(z:ℂ)) k (Wμ t) (hWmap t) hpos
  exact hApply M0 reference L Hb K0 Z0 hL hHb hPrior hZ a ha μ hFinite Wμ Ew Cμ Ec
    hWmap hCmap hWeak hCross hBoundary

end GramCov.RecordMeasure
