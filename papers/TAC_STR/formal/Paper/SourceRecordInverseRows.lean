import Paper.SourceRecordMatrix
import Paper.SourceReferenceSignals
set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix GramCov.SourceWeak Paper002.Moment
open scoped BigOperators

theorem source_actual_record_inverse_with_rows (p q r k : ℕ) (D Ac Bc B : ℝ[X])
    (hp : 1≤p) (hFB : B=D*Bc) (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : (r+1)+k+1=p+q)
    (S : (Fin (r+1) → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q (r+1) Ac Bc).comp S=LinearMap.id)
    (W : Matrix (Fin (r+1)) (Fin (r+1)) ℝ) (hW : IsUnit W)
    (originalPrior : Matrix (Fin (r+1) ⊕ Fin (k+1)) (Fin (r+1) ⊕ Fin (k+1)) ℝ)
    (hprior : originalPrior.PosDef) (qinit : ℤ → ℝ) (Ybound : ℝ) (hYbound : 0≤Ybound) :
    let Γ:=LinearMap.toMatrix' ((fullCoordinateMap p q (r+1) k Ac Bc S).comp
      (Matrix.toLin' (strongWhiteningBlock (r+1) (k+1) W)))
    let b:=Polynomial.toFn (r+1) Bc
    let F:=CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix b)
    let c:=(-W)*ᵥCanonicalNoise.inputImpulse b
    ∃ cP : Fin (r+1) → ℕ → ℝ,∃ K Cb ρ : ℝ,
      0≤K ∧ 0≤Cb ∧ 0<ρ ∧ ρ<1 ∧
      (∀ i,Summable (fun n=>|cP i n|)) ∧
      (∀ i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=
        (sourceWhitenedTransferNumerator p q (r+1) D S W i:PowerSeries ℝ)) ∧
      ∀ (Y U w : ℤ → ℝ),
      (∀ n : ℕ,polynomialFilter (1+D*Ac) Y (n:ℤ)=
        polynomialFilter (D*Bc) U (n:ℤ)+w (n:ℤ)) →
      (∀ t : ℤ,t<0 → (polynomialFilter Bc U-polynomialFilter Ac Y) t=qinit t) →
      ∃ ξ : ℕ → Fin (r+1) → ℝ,∃ Cξ : ℝ,0≤Cξ ∧
        (∀ n : ℕ,‖WithLp.toLp 2 (ξ n)‖≤Cξ*ρ^n) ∧
        (∀ n : ℕ,∀ i : Fin (r+1),(Γᵀ*ᵥsignalRegressor p q Y U (n:ℤ)) (Sum.inl i)=
          linearNoiseRun F c (fun j (_ : Unit)=>w (j:ℤ)) n () i+
          preservedResponse (-(k:ℤ)) (polynomialFilter Bc U-polynomialFilter Ac Y) (cP i) (n:ℤ)+ξ n i) ∧
        ∀ (Yr Ur : ℤ → ℝ),
        (∀ t : ℤ,t<0 → Yr t=0) → (∀ t : ℤ,t<0 → Ur t=0) →
        polynomialFilter (1+D*Ac) Yr=polynomialFilter (D*Bc) Ur →
        (∀ t : ℤ,|Yr t|≤Ybound) →
        ∀ (N T : ℕ) (L a K₀ : ℝ),
        let obs:=fun n=>Γᵀ*ᵥsignalRegressor p q Y U (n:ℤ)
        let ref:=fun n=>Γᵀ*ᵥsignalRegressor p q Yr Ur (n:ℤ)
        let M₀:=originalPrior+∑ n∈Finset.range N,Matrix.vecMulVec (obs n) (obs n)
        let A:=M₀+(T:ℝ) • strongProjection (Fin (r+1)) (Fin (k+1))+
          (∑ n∈Finset.range T,Matrix.vecMulVec (ref n) (ref n))+a • weakProjection (Fin (r+1)) (Fin (k+1))
        let qsig:=polynomialFilter Bc U-polynomialFilter Ac Y
        let Z:=originalPrior.toBlocks₁₂+
          ∑ n∈Finset.range N,Matrix.vecMulVec
            (linearNoiseRun F c (fun j (_ : Unit)=>w (j:ℤ)) n ()+ξ n)
            (fun i : Fin (k+1)=>qsig ((n:ℤ)-(i:ℤ)))
        0<L → 0≤a →
        (M₀-L • (1:Matrix (Fin (r+1) ⊕ Fin (k+1)) (Fin (r+1) ⊕ Fin (k+1)) ℝ)).PosSemidef →
        Cb*(1+actualRecordEndEnergy (sourceWhitenedTransferNumerator p q (r+1) D S W)
          Bc k (-(k:ℤ)) (N:ℤ) qsig cP)≤L/2 →
        ‖euclideanOperator Z‖≤K₀*L →
        ‖euclideanOperator (strongProjection (Fin (r+1)) (Fin (k+1))*A⁻¹)‖≤(K+K₀)/(L+(T:ℝ)) := by
  dsimp only
  have hBc:=(factored_minimum_phase B D Bc hFB hmin).2
  have hD:=(factored_minimum_phase B D Bc hFB hmin).1
  have hBc0 : Bc.coeff 0≠0 := by
    intro hz
    apply hBc 0 (by simp)
    rw [←Polynomial.coeff_zero_eq_aeval_zero',hz,map_zero]
  obtain ⟨cP,K,hK,hcs,hgeom,hcP,hinvbound⟩:=actual_rational_records_inverse_uniform
    (sourceWhitenedTransferNumerator p q (r+1) D S W) Bc hBc
  obtain ⟨cD,KD,hKD,hcD,hDlaw,hDref⟩:=source_reference_filter_bounded D hD
  obtain ⟨Cb,hCb,hboundary⟩:=actual_record_boundary_uniform
    (sourceWhitenedTransferNumerator p q (r+1) D S W) Bc k cP hcs originalPrior.toBlocks₂₂ qinit
    (Ybound*KD) (mul_nonneg hYbound hKD)
  obtain ⟨ρ,hρ,hρ1,hdecomp⟩:=source_actual_strong_decomposition p q r k D Ac Bc B hp hFB hmin
    hAc hA hB hsize S hS W hW cP hcP
  obtain ⟨cinv,h0,hs,hgeo,hinv⟩:=minimum_phase_causal_inverse Bc hBc
  refine ⟨cP,K,Cb,ρ,hK,hCb,hρ,hρ1,hcs,hcP,?_⟩
  intro Y U w hplant hinit
  obtain ⟨ξ,Cξ,hCξ,hrows,hξ⟩:=hdecomp Y U w hplant
  refine ⟨ξ,Cξ,hCξ,hξ,hrows,?_⟩
  intro Yr Ur hYr hUr hrefplant hrefbound N T L a K₀
  let Γ:=LinearMap.toMatrix' ((fullCoordinateMap p q (r+1) k Ac Bc S).comp
      (Matrix.toLin' (strongWhiteningBlock (r+1) (k+1) W)))
  let obs:=fun n : ℕ=>Γᵀ*ᵥsignalRegressor p q Y U (n:ℤ)
  let ref:=fun n : ℕ=>Γᵀ*ᵥsignalRegressor p q Yr Ur (n:ℤ)
  let M₀:=originalPrior+∑ n∈Finset.range N,Matrix.vecMulVec (obs n) (obs n)
  let A:=M₀+(T:ℝ) • strongProjection (Fin (r+1)) (Fin (k+1))+
    (∑ n∈Finset.range T,Matrix.vecMulVec (ref n) (ref n))+a • weakProjection (Fin (r+1)) (Fin (k+1))
  let qsig:=polynomialFilter Bc U-polynomialFilter Ac Y
  let qr:=polynomialFilter Bc Ur-polynomialFilter Ac Yr
  let h:=retainedRecord (-(k:ℤ)) (N:ℤ) qsig
  let rr:=retainedRecord 0 (T:ℤ) qr
  let I:=Finset.Ico (-(k:ℤ)) (0:ℤ)
  let O:=Finset.Ico (N:ℤ) ((N:ℤ)+(k:ℤ))
  let R:=Finset.Ico (T:ℤ) ((T:ℤ)+(k:ℤ))
  let Ew:=originalPrior.toBlocks₂₂-recordWeakRows h k I-recordWeakRows h k O-recordWeakRows rr k R
  let Ec:= -recordCrossRows h cP k I-recordCrossRows h cP k O-recordCrossRows rr cP k R
  let g:=fun t : ℤ=>linearNoiseRun
    (CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix (Polynomial.toFn (r+1) Bc)))
    ((-W)*ᵥCanonicalNoise.inputImpulse (Polynomial.toFn (r+1) Bc))
    (fun j (_ : Unit)=>w (j:ℤ)) t.toNat ()+ξ t.toNat
  let Z:=originalPrior.toBlocks₁₂+∑ n∈Finset.range N,Matrix.vecMulVec (g (n:ℤ)) (fun i : Fin (k+1)=>qsig ((n:ℤ)-(i:ℤ)))
  intro hL ha hM hentry hZ
  have hqr : ∀ t : ℤ,|qr t|≤Ybound*KD := by
    have he:=actual_reference_weak_signal D Ac Bc cD cD hDlaw hDlaw Yr Ur hYr hUr hrefplant
    have hh:=(hDref Yr Ybound hYbound hrefbound).2.2
    simpa only [qr,he] using hh
  have hE:=hboundary N T qsig qr hBc0 hcP hinit hqr
  have hE' : ‖euclideanOperator Ew‖+‖euclideanOperator Ec‖≤L/2:=hE.trans hentry
  have hMpsd : M₀.PosSemidef:=hprior.posSemidef.add (reference_sum_positive obs N)
  have hMsym : M₀ᵀ=M₀:=by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hMpsd.isHermitian.eq
  have hblock:=symmetric_source_information_blocks (r+1) (k+1) M₀ hMsym ref T a
  change Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₁₂ᵀ A.toBlocks₂₂=A at hblock
  have hweak:=actual_source_weak_record_identity p q (r+1) k Ac Bc hAc hA hB S W Y U Yr Ur hYr hUr N T originalPrior.toBlocks₂₂ a
  dsimp only at hweak
  simp_rw [integer_prefix_sum_nat] at hweak
  have hWblock : A.toBlocks₂₂=realRecordGram h (k+1)+realRecordGram rr (k+1)+a • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℝ)+Ew := by
    rw [←hweak]
    ext i j
    simp only [A,M₀,obs,ref,Γ,Matrix.toBlocks₂₂,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.sum_apply,Matrix.vecMulVec_apply,strongProjection,weakProjection,
      Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,mul_zero,add_zero]
  have hcross:=actual_source_cross_record_identity p q (r+1) k D Ac Bc hAc hA hB hsize S hS W cinv hinv cP hcP
    Y U Yr Ur hYr hUr hrefplant N T g (fun n i=>by
      rw [←actual_gamma_strong_row,hrows]
      simp only [g,Int.toNat_natCast,Pi.add_apply]
      ring) originalPrior.toBlocks₁₂
  dsimp only at hcross
  simp_rw [integer_prefix_sum_nat] at hcross
  have hCblock : A.toBlocks₁₂=realRecordCross h cP (k+1)+realRecordCross rr cP (k+1)+Z+Ec := by
    rw [←hcross]
    ext i j
    simp only [A,M₀,obs,ref,Γ,Matrix.toBlocks₁₂,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.sum_apply,Matrix.vecMulVec_apply,strongProjection,weakProjection,
      Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,mul_zero,add_zero]
  have hh:=hinvbound h rr A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₂ Ew Z Ec M₀ ref T L a (L/2) K₀
    hL ha le_rfl hM hblock hWblock hCblock hE' hZ
  simpa only [hblock] using hh

end GramCov.RecordMeasure
