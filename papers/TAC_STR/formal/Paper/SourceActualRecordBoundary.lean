import Paper.SourceRecordBound
import Paper.SourceGlobalRecord
import Paper.BurstRecordExtraState
import Paper.SourceReferenceSignals
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking GramCov.LocalEnergy
open scoped BigOperators
open Paper002.Moment.BurstWindow

/-- The actual A.5 restart correction matrices have their claimed C(1+norm(a_N)^2) bound, with the fixed original prior and actual preserved filter history. -/
theorem source_actual_restart_boundary_uniform (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc : ℝ[X]) (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z (D*Bc)≠0) (hb : truth (Fin.natAdd p 0)≠0)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (s_init : Paper002.ClosedState p q) (Y : ℝ) (hY : 0≤Y)
    (cP : Fin m→ℕ→ℝ) (hcs : ∀i,Summable (fun n=>|cP i n|))
    (hcP : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=
      (sourceWhitenedTransferNumerator p (q+1) m D S W i:PowerSeries ℝ)) :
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
      ‖euclideanOperator (-recordCrossRows h cP k I-recordCrossRows h cP k O-recordCrossRows ref cP k Rb)‖≤Cb*(1+‖WithLp.toLp 2 aN‖^2) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let P:=sourceWhitenedTransferNumerator p (q+1) m D S W
  let ef : Fin m⊕Fin (k+1)≃Fin (m+(k+1)):=finSumFinEquiv
  let originalPrior:=Matrix.reindex ef.symm ef.symm (Γᵀ*s_init.1.2*Γ)
  let qinit:=polynomialFilter Bc (actualInputSignal p q truth s_init 0 0)-
    polynomialFilter Ac (actualOutputSignal p q truth s_init 0 0)
  have hDmin:=(factored_minimum_phase (D*Bc) D Bc rfl hmin).1
  have hBcmin:=(factored_minimum_phase (D*Bc) D Bc rfl hmin).2
  have hBc0 : Bc.coeff 0≠0:=by
    intro hz
    apply hBcmin 0 (by simp)
    rw [←Polynomial.coeff_zero_eq_aeval_zero',hz,map_zero]
  obtain ⟨cD,KD,hKD,hcD,hDlaw,hDref⟩:=source_reference_filter_bounded D hDmin
  obtain ⟨Cb,hCb,hBoundary⟩:=actual_record_boundary_full_state_uniform P Bc k cP hcs originalPrior.toBlocks₂₂ qinit (Y*KD) (mul_nonneg hY hKD)
  refine ⟨Cb+1,by positivity,?_⟩
  intro rg wg r hr N T kernelDim Vk
  let qsig:=polynomialFilter Bc (actualInputSignal p q truth s_init rg wg)-
    polynomialFilter Ac (actualOutputSignal p q truth s_init rg wg)
  let Yr:=fixedOutputSignal p q truth truth r 0
  let Ur:=fixedInputSignal p q truth truth r 0
  let qr:=polynomialFilter Bc Ur-polynomialFilter Ac Yr
  have hYr (t : ℤ) : |Yr t|≤Y:=by
    by_cases ht : 0≤t
    · obtain ⟨n,rfl⟩:=Int.eq_ofNat_of_zero_le ht
      change |fixedOutputSignal p q truth truth r 0 (n:ℤ)|≤Y
      rw [actual_true_reference_output p q truth r hb]
      exact hr n
    · change |fixedOutputSignal p q truth truth r 0 t|≤Y
      rw [fixed_output_negative p q truth truth r 0 t (by omega),abs_zero]
      exact hY
  have hqr (t : ℤ) : |qr t|≤Y*KD:=by
    have he:=actual_reference_weak_signal D Ac Bc cD cD hDlaw hDlaw Yr Ur
      (fixed_output_negative p q truth truth r 0) (fixed_input_negative p q truth truth r 0)
      (actual_true_reference_plant p q truth D Ac Bc hmodelA hmodelB r)
    have hh:=(hDref Yr Y hY hYr).2.2 t
    simpa only [qr,he] using hh
  have hh:=hBoundary N T qsig qr hBc0 hcP
    (fun t ht=>source_original_weak_history p q truth s_init Ac Bc rg wg t ht) hqr
    (actualExpandedExtraFinState p q m kernelDim truth (sourceNoiseMatrix m Bc W) (sourceNoiseImpulse m Bc W) Vk s_init rg wg N)
  have hextra:=actual_full_record_extra_norm p q m k kernelDim truth Ac Bc P cP
    (sourceNoiseMatrix m Bc W) (sourceNoiseImpulse m Bc W) Vk s_init rg wg N
  rw [hextra] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

end GramCov.RecordMeasure
