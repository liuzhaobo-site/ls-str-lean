import Paper.SourceActualRecordBoundary
import Paper.SourceRecordMatrix
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option Elab.async false
namespace GramCov.RecordMeasure
open Real Matrix Polynomial MeasureTheory AddCircle Paper002 Paper002.Moment GramCov.SourceWeak
  GramCov.FrozenTracking GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.GrowthState
open scoped BigOperators Topology NNReal ENNReal ComplexConjugate
open Paper002.Moment.BurstWindow

theorem source_record_representation_complete (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z (D*Bc)≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (s_init : Paper002.ClosedState p q) (Ybound : ℝ) (hYbound : 0≤Ybound) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let Γs:=LinearMap.toMatrix' ((fullCoordinateMap p (q+1) m k Ac Bc S).comp
      (Matrix.toLin' (strongWhiteningBlock m (k+1) W)))
    let ef : Fin m⊕Fin (k+1)≃Fin (m+(k+1)):=finSumFinEquiv
    let originalPrior:=Matrix.reindex ef.symm ef.symm (Γᵀ*s_init.1.2*Γ)
    let P:=sourceWhitenedTransferNumerator p (q+1) m D S W
    ∃cP : Fin m→ℕ→ℝ,∃Cb : ℝ,0<Cb ∧
      (∀i,Summable (fun n=>|cP i n|)) ∧
      (∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(P i:PowerSeries ℝ)) ∧
      ∀(rglobal wglobal r : ℕ→ℝ),(∀j,|r j|≤Ybound)→∀(N T : ℕ)(a : ℝ)(kernelDim : ℕ)
        (Vk : Matrix (Fin (p+(q+1))) (Fin kernelDim) ℝ),
      let Y:=actualOutputSignal p q truth s_init rglobal wglobal
      let U:=actualInputSignal p q truth s_init rglobal wglobal
      let Yr:=fixedOutputSignal p q truth truth r 0
      let Ur:=fixedInputSignal p q truth truth r 0
      let obs:=fun n : ℕ=>Γsᵀ*ᵥsignalRegressor p (q+1) Y U (n:ℤ)
      let ref:=fun n : ℕ=>Γsᵀ*ᵥsignalRegressor p (q+1) Yr Ur (n:ℤ)
      let M0:=originalPrior+∑n∈Finset.range N,Matrix.vecMulVec (obs n) (obs n)
      let Bt:=M0+(T:ℝ) • strongProjection (Fin m) (Fin (k+1))+
        (∑n∈Finset.range T,Matrix.vecMulVec (ref n) (ref n))+a • weakProjection (Fin m) (Fin (k+1))
      let qsig:=polynomialFilter Bc U-polynomialFilter Ac Y
      let qr:=polynomialFilter Bc Ur-polynomialFilter Ac Yr
      let h:=retainedRecord (-(k:ℤ)) (N:ℤ) qsig
      let rr:=retainedRecord 0 (T:ℤ) qr
      let I:=Finset.Ico (-(k:ℤ)) (0:ℤ)
      let O:=Finset.Ico (N:ℤ) ((N:ℤ)+(k:ℤ))
      let Rb:=Finset.Ico (T:ℤ) ((T:ℤ)+(k:ℤ))
      let Ew:=originalPrior.toBlocks₂₂-recordWeakRows h k I-recordWeakRows h k O-recordWeakRows rr k Rb
      let Ec:= -recordCrossRows h cP k I-recordCrossRows h cP k O-recordCrossRows rr cP k Rb
      let g:=fun t : ℤ=>fun i : Fin m=>(Γsᵀ*ᵥsignalRegressor p (q+1) Y U t) (Sum.inl i)-
        preservedResponse (-(k:ℤ)) qsig (cP i) t
      let Z:=originalPrior.toBlocks₁₂+∑n∈Finset.range N,Matrix.vecMulVec (g (n:ℤ))
        (fun i : Fin (k+1)=>qsig ((n:ℤ)-(i:ℤ)))
      let aN:=actualFullExpandedState p q m k kernelDim truth Ac Bc P cP
        (sourceNoiseMatrix m Bc W) (sourceNoiseImpulse m Bc W) Vk s_init rglobal wglobal N
      Matrix.reindex ef ef M0=Γᵀ*(Paper002.closedRun p q truth s_init rglobal wglobal N).1.2*Γ ∧
      Bt.toBlocks₂₂=realRecordGram h (k+1)+realRecordGram rr (k+1)+a • (1:Mat (k+1))+Ew ∧
      Bt.toBlocks₁₂=realRecordCross h cP (k+1)+realRecordCross rr cP (k+1)+Z+Ec ∧
      (realRecordGram h (k+1)+realRecordGram rr (k+1)).map (algebraMap ℝ ℂ)=
        measuredGram (d:=k+1) (recordMeasure h+recordMeasure rr) (fun x=>fourier 1 x) ∧
      (realRecordCross h cP (k+1)+realRecordCross rr cP (k+1)).map (algebraMap ℝ ℂ)=
        measuredCross (d:=k+1) (recordMeasure h+recordMeasure rr) (fun x=>fourier 1 x)
          (fun i z=>Polynomial.aeval z (P i)/Polynomial.aeval z Bc) ∧
      IsFiniteMeasure (recordMeasure h+recordMeasure rr) ∧
      ‖euclideanOperator Ew‖+‖euclideanOperator Ec‖≤Cb*(1+‖WithLp.toLp 2 aN‖^2) := by
  classical
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let Γs:=LinearMap.toMatrix' ((fullCoordinateMap p (q+1) m k Ac Bc S).comp
    (Matrix.toLin' (strongWhiteningBlock m (k+1) W)))
  let ef : Fin m⊕Fin (k+1)≃Fin (m+(k+1)):=finSumFinEquiv
  let originalPrior:=Matrix.reindex ef.symm ef.symm (Γᵀ*s_init.1.2*Γ)
  let P:=sourceWhitenedTransferNumerator p (q+1) m D S W
  have hBcmin:=(factored_minimum_phase (D*Bc) D Bc rfl hmin).2
  obtain ⟨cP,hcs,hcgeom,hcP,hFourier⟩:=source_rational_pair_record_representation (d:=k+1) P Bc hBcmin
  have hb : truth (Fin.natAdd p 0)≠0:=by
    have hz : (impulseInputPolynomial p q truth).coeff 0≠0:=by
      intro hz
      apply hmin 0 (by simp)
      rw [←hmodelB,←Polynomial.coeff_zero_eq_aeval_zero',hz,map_zero]
    rw [input_polynomial_ofFn,Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ q)] at hz
    exact hz
  obtain ⟨Cb,hCb,hBoundary⟩:=source_actual_restart_boundary_uniform p q m k truth D Ac Bc
    hmodelA hmodelB hmin hb S W s_init Ybound hYbound cP hcs hcP
  obtain ⟨cinv,h0,hs,hgeom,hinv⟩:=minimum_phase_causal_inverse Bc hBcmin
  refine ⟨cP,Cb,hCb,hcs,hcP,?_⟩
  intro rg wg r hr N T a kernelDim Vk
  let Y:=actualOutputSignal p q truth s_init rg wg
  let U:=actualInputSignal p q truth s_init rg wg
  let Yr:=fixedOutputSignal p q truth truth r 0
  let Ur:=fixedInputSignal p q truth truth r 0
  let obs:=fun n : ℕ=>Γsᵀ*ᵥsignalRegressor p (q+1) Y U (n:ℤ)
  let ref:=fun n : ℕ=>Γsᵀ*ᵥsignalRegressor p (q+1) Yr Ur (n:ℤ)
  let M0:=originalPrior+∑n∈Finset.range N,Matrix.vecMulVec (obs n) (obs n)
  let Bt:=M0+(T:ℝ) • strongProjection (Fin m) (Fin (k+1))+
    (∑n∈Finset.range T,Matrix.vecMulVec (ref n) (ref n))+a • weakProjection (Fin m) (Fin (k+1))
  let qsig:=polynomialFilter Bc U-polynomialFilter Ac Y
  let qr:=polynomialFilter Bc Ur-polynomialFilter Ac Yr
  let h:=retainedRecord (-(k:ℤ)) (N:ℤ) qsig
  let rr:=retainedRecord 0 (T:ℤ) qr
  let I:=Finset.Ico (-(k:ℤ)) (0:ℤ)
  let O:=Finset.Ico (N:ℤ) ((N:ℤ)+(k:ℤ))
  let Rb:=Finset.Ico (T:ℤ) ((T:ℤ)+(k:ℤ))
  let Ew:=originalPrior.toBlocks₂₂-recordWeakRows h k I-recordWeakRows h k O-recordWeakRows rr k Rb
  let Ec:= -recordCrossRows h cP k I-recordCrossRows h cP k O-recordCrossRows rr cP k Rb
  let g:=fun t : ℤ=>fun i : Fin m=>(Γsᵀ*ᵥsignalRegressor p (q+1) Y U t) (Sum.inl i)-
    preservedResponse (-(k:ℤ)) qsig (cP i) t
  let Z:=originalPrior.toBlocks₁₂+∑n∈Finset.range N,Matrix.vecMulVec (g (n:ℤ))
    (fun i : Fin (k+1)=>qsig ((n:ℤ)-(i:ℤ)))
  have hYr:=fixed_output_negative p q truth truth r 0
  have hUr:=fixed_input_negative p q truth truth r 0
  have hRef:=actual_true_reference_plant p q truth D Ac Bc hmodelA hmodelB r
  have hweak:=actual_source_weak_record_identity p (q+1) m k Ac Bc hAc hA hB S W Y U Yr Ur hYr hUr N T originalPrior.toBlocks₂₂ a
  dsimp only at hweak
  simp_rw [integer_prefix_sum_nat] at hweak
  have hWblock : Bt.toBlocks₂₂=realRecordGram h (k+1)+realRecordGram rr (k+1)+a • (1:Mat (k+1))+Ew:=by
    rw [←hweak]
    ext i j
    simp only [Bt,M0,obs,ref,Γs,Matrix.toBlocks₂₂,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.sum_apply,Matrix.vecMulVec_apply,strongProjection,weakProjection,
      Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,mul_zero,add_zero]
  have hcross:=actual_source_cross_record_identity p (q+1) m k D Ac Bc hAc hA hB hsize S hS W cinv hinv cP hcP
    Y U Yr Ur hYr hUr hRef N T g (fun n i=>by
      rw [←actual_gamma_strong_row]
      simp only [g]
      ring) originalPrior.toBlocks₁₂
  dsimp only at hcross
  simp_rw [integer_prefix_sum_nat] at hcross
  have hCblock : Bt.toBlocks₁₂=realRecordCross h cP (k+1)+realRecordCross rr cP (k+1)+Z+Ec:=by
    rw [←hcross]
    ext i j
    simp only [Bt,M0,obs,ref,Γs,Matrix.toBlocks₁₂,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.sum_apply,Matrix.vecMulVec_apply,strongProjection,weakProjection,
      Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,mul_zero,add_zero]
  exact ⟨source_original_prior_restart_information p q m k truth Ac Bc S W s_init rg wg N,hWblock,hCblock,
    (hFourier h rr).1,(hFourier h rr).2,pair_record_measure_finite h rr,hBoundary rg wg r hr N T kernelDim Vk⟩
end GramCov.RecordMeasure
