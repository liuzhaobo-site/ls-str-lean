import Paper.SourceAnalyticInverseComplete
import Paper.SourceActualRecordBoundary
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial MeasureTheory GramCov.RLS Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking GramCov.LocalEnergy
open scoped BigOperators
open Paper002.Moment.BurstWindow

/-- The two parts of original A.5: all analytic-transfer measure families and the actual restart boundary estimate. -/
theorem original_inverse_with_restart_bounds :
(∀ [mCircle : MeasurableSpace Circle] [BorelSpace Circle] (m k : ℕ) (T : Fin m→ℂ→ℂ) (R : ℝ)
    (hR : 1<R) (hT : ∀i,DifferentiableOn ℂ (T i) (Metric.ball 0 R)),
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
  ∀t,‖euclideanOperator (strongProjection (Fin m) (Fin (k+1))*(B t)⁻¹)‖≤(K+K0)/(L+t)) ∧
(∀ (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (D Ac Bc : ℝ[X]) (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z (D*Bc)≠0) (hb : truth (Fin.natAdd p 0)≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (s_init : Paper002.ClosedState p q) (Y : ℝ) (hY : 0≤Y)
    (cP : Fin m→ℕ→ℝ) (hcs : ∀i,Summable (fun n=>|cP i n|))
    (hcP : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=
      (sourceWhitenedTransferNumerator p (q+1) m D S W i:PowerSeries ℝ)),
let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
let P:=sourceWhitenedTransferNumerator p (q+1) m D S W
let ef : Fin m⊕Fin (k+1)≃Fin (m+(k+1)):=finSumFinEquiv
let originalPrior:=Matrix.reindex ef.symm ef.symm (Γᵀ*s_init.1.2*Γ)
∃Cb : ℝ,0<Cb ∧ ∀(rglobal wglobal r : ℕ→ℝ),(∀j,|r j|≤Y)→∀(N T kernelDim : ℕ)
  (Vk : Matrix (Fin (p+(q+1))) (Fin kernelDim) ℝ),
  let qsig:=polynomialFilter Bc (actualInputSignal p q truth s_init rglobal wglobal)-
    polynomialFilter Ac (actualOutputSignal p q truth s_init rglobal wglobal)
  let qr:=polynomialFilter Bc (fixedInputSignal p q truth truth r 0)-
    polynomialFilter Ac (fixedOutputSignal p q truth truth r 0)
  let h:=retainedRecord (-(k:ℤ)) (N:ℤ) qsig
  let ref:=retainedRecord 0 (T:ℤ) qr
  let I:=Finset.Ico (-(k:ℤ)) (0:ℤ)
  let O:=Finset.Ico (N:ℤ) ((N:ℤ)+(k:ℤ))
  let Rb:=Finset.Ico (T:ℤ) ((T:ℤ)+(k:ℤ))
  let aN:=actualFullExpandedState p q m k kernelDim truth Ac Bc P cP
    (sourceNoiseMatrix m Bc W) (sourceNoiseImpulse m Bc W) Vk s_init rglobal wglobal N
  ‖euclideanOperator (originalPrior.toBlocks₂₂-recordWeakRows h k I-recordWeakRows h k O-recordWeakRows ref k Rb)‖+
  ‖euclideanOperator (-recordCrossRows h cP k I-recordCrossRows h cP k O-recordCrossRows ref cP k Rb)‖≤Cb*(1+‖WithLp.toLp 2 aN‖^2)) := by
  exact ⟨@analytic_inverse_all_positive_measures,@source_actual_restart_boundary_uniform⟩

end GramCov.RecordMeasure
