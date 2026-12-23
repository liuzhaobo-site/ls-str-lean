import Paper.SourceDecomposition
import Paper.ReferencePhysical
import Paper.RecordAssembly
set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix GramCov.SourceWeak Paper002.Moment
open scoped BigOperators

theorem actual_gamma_weak_rows (p q m k : ℕ) (Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (W : Matrix (Fin m) (Fin m) ℝ) (Y U : ℤ → ℝ) (t : ℤ) (i : Fin (k+1)) :
    let Γ:=LinearMap.toMatrix' ((fullCoordinateMap p q m k Ac Bc S).comp
      (Matrix.toLin' (strongWhiteningBlock m (k+1) W)))
    (Γᵀ*ᵥsignalRegressor p q Y U t) (Sum.inr i)=
      (polynomialFilter Bc U-polynomialFilter Ac Y) (t-(i:ℤ)) := by
  dsimp only
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin']
  change (∑ a,(LinearMap.toMatrix' (fullCoordinateMap p q m k Ac Bc S)*
    strongWhiteningBlock m (k+1) W) a (Sum.inr i)*signalRegressor p q Y U t a)=_
  simp_rw [whitened_gamma_weak_columns,full_coordinate_weak_columns]
  exact actual_weak_regressor_lags p q k Ac Bc hAc hA hB Y U t i

theorem actual_source_weak_record_identity (p q m k : ℕ) (Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (W : Matrix (Fin m) (Fin m) ℝ) (Y U Yr Ur : ℤ → ℝ)
    (hYr : ∀ t : ℤ,t<0 → Yr t=0) (hUr : ∀ t : ℤ,t<0 → Ur t=0)
    (N T : ℕ) (prior : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (a : ℝ) :
    let Γ:=LinearMap.toMatrix' ((fullCoordinateMap p q m k Ac Bc S).comp
      (Matrix.toLin' (strongWhiteningBlock m (k+1) W)))
    let qsig:=polynomialFilter Bc U-polynomialFilter Ac Y
    let qr:=polynomialFilter Bc Ur-polynomialFilter Ac Yr
    let h:=retainedRecord (-(k:ℤ)) (N:ℤ) qsig
    let ref:=retainedRecord 0 (T:ℤ) qr
    prior+
      (∑ t∈Finset.Ico (0:ℤ) (N:ℤ),Matrix.vecMulVec
        (fun i : Fin (k+1)=>(Γᵀ*ᵥsignalRegressor p q Y U t) (Sum.inr i))
        (fun i : Fin (k+1)=>(Γᵀ*ᵥsignalRegressor p q Y U t) (Sum.inr i)))+
      (∑ t∈Finset.Ico (0:ℤ) (T:ℤ),Matrix.vecMulVec
        (fun i : Fin (k+1)=>(Γᵀ*ᵥsignalRegressor p q Yr Ur t) (Sum.inr i))
        (fun i : Fin (k+1)=>(Γᵀ*ᵥsignalRegressor p q Yr Ur t) (Sum.inr i)))+
      a • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℝ)=
      realRecordGram h (k+1)+realRecordGram ref (k+1)+a • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℝ)+
        (prior-recordWeakRows h k (Finset.Ico (-(k:ℤ)) 0)-
          recordWeakRows h k (Finset.Ico (N:ℤ) ((N:ℤ)+(k:ℤ)))-
          recordWeakRows ref k (Finset.Ico (T:ℤ) ((T:ℤ)+(k:ℤ)))) := by
  dsimp only
  simp_rw [actual_gamma_weak_rows p q m k Ac Bc hAc hA hB S W]
  apply source_record_weak_block_identity
  intro t ht
  simp only [Pi.sub_apply,zero_prehistory_polynomial_filter _ _ hUr t ht,
    zero_prehistory_polynomial_filter _ _ hYr t ht,sub_self]

theorem actual_source_cross_record_identity (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q)
    (hsize : m+k+1=p+q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (W : Matrix (Fin m) (Fin m) ℝ) (cinv : ℕ → ℝ)
    (hinv : (Bc:PowerSeries ℝ)*PowerSeries.mk cinv=1)
    (cP : Fin m → ℕ → ℝ)
    (hcP : ∀ i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=
      (sourceWhitenedTransferNumerator p q m D S W i:PowerSeries ℝ))
    (Y U Yr Ur : ℤ → ℝ)
    (hYr : ∀ t : ℤ,t<0 → Yr t=0) (hUr : ∀ t : ℤ,t<0 → Ur t=0)
    (hrefplant : polynomialFilter (1+D*Ac) Yr=polynomialFilter (D*Bc) Ur)
    (N T : ℕ) (g : ℤ → Fin m → ℝ)
    (hg : ∀ n : ℕ,∀ i : Fin m,
      signedParameterEquiv p q (S (Wᵀ*ᵥPi.single i (1:ℝ))) ⬝ᵥsignalRegressor p q Y U (n:ℤ)=
        g (n:ℤ) i+preservedResponse (-(k:ℤ))
          (polynomialFilter Bc U-polynomialFilter Ac Y) (cP i) (n:ℤ))
    (prior : Matrix (Fin m) (Fin (k+1)) ℝ) :
    let Γ:=LinearMap.toMatrix' ((fullCoordinateMap p q m k Ac Bc S).comp
      (Matrix.toLin' (strongWhiteningBlock m (k+1) W)))
    let qsig:=polynomialFilter Bc U-polynomialFilter Ac Y
    let qr:=polynomialFilter Bc Ur-polynomialFilter Ac Yr
    let h:=retainedRecord (-(k:ℤ)) (N:ℤ) qsig
    let ref:=retainedRecord 0 (T:ℤ) qr
    prior+
      (∑ t∈Finset.Ico (0:ℤ) (N:ℤ),Matrix.vecMulVec
        (fun i : Fin m=>(Γᵀ*ᵥsignalRegressor p q Y U t) (Sum.inl i))
        (fun i : Fin (k+1)=>(Γᵀ*ᵥsignalRegressor p q Y U t) (Sum.inr i)))+
      (∑ t∈Finset.Ico (0:ℤ) (T:ℤ),Matrix.vecMulVec
        (fun i : Fin m=>(Γᵀ*ᵥsignalRegressor p q Yr Ur t) (Sum.inl i))
        (fun i : Fin (k+1)=>(Γᵀ*ᵥsignalRegressor p q Yr Ur t) (Sum.inr i)))=
      realRecordCross h cP (k+1)+realRecordCross ref cP (k+1)+
        (prior+∑ t∈Finset.Ico (0:ℤ) (N:ℤ),Matrix.vecMulVec (g t) (fun i : Fin (k+1)=>qsig (t-(i:ℤ))))+
        (-recordCrossRows h cP k (Finset.Ico (-(k:ℤ)) 0)-
          recordCrossRows h cP k (Finset.Ico (N:ℤ) ((N:ℤ)+(k:ℤ)))-
          recordCrossRows ref cP k (Finset.Ico (T:ℤ) ((T:ℤ)+(k:ℤ)))) := by
  dsimp only
  simp_rw [actual_gamma_weak_rows p q m k Ac Bc hAc hA hB S W]
  simp_rw [actual_reference_strong_response p q m k D Ac Bc hAc hA hB hsize S hS W cinv hinv cP hcP Yr Ur hYr hUr hrefplant]
  apply source_record_cross_block_identity k N T
    (polynomialFilter Bc U-polynomialFilter Ac Y) (polynomialFilter Bc Ur-polynomialFilter Ac Yr)
    (fun t ht=>by simp only [Pi.sub_apply,zero_prehistory_polynomial_filter _ _ hUr t ht,
      zero_prehistory_polynomial_filter _ _ hYr t ht,sub_self]) cP _ g
  intro t ht i
  have ht0 : 0≤t:=(Finset.mem_Ico.mp ht).1
  have he : (t.toNat:ℤ)=t:=Int.toNat_of_nonneg ht0
  rw [actual_gamma_strong_row]
  simpa only [he] using hg t.toNat i


/-- The cross identity now uses the genuine canonical noise state plus the derived old-history tail. -/
theorem source_actual_record_cross (p q r k : ℕ) (D Ac Bc B : ℝ[X])
    (hp : 1≤p) (hFB : B=D*Bc) (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : (r+1)+k+1=p+q)
    (S : (Fin (r+1) → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q (r+1) Ac Bc).comp S=LinearMap.id)
    (W : Matrix (Fin (r+1)) (Fin (r+1)) ℝ) (hW : IsUnit W)
    (cP : Fin (r+1) → ℕ → ℝ)
    (hcP : ∀ i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=
      (sourceWhitenedTransferNumerator p q (r+1) D S W i:PowerSeries ℝ)) :
    let Γ:=LinearMap.toMatrix' ((fullCoordinateMap p q (r+1) k Ac Bc S).comp
      (Matrix.toLin' (strongWhiteningBlock (r+1) (k+1) W)))
    let b:=Polynomial.toFn (r+1) Bc
    let F:=CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix b)
    let c:=(-W)*ᵥCanonicalNoise.inputImpulse b
    ∃ ρ : ℝ,0<ρ ∧ ρ<1 ∧ ∀ (Y U w : ℤ → ℝ),
      (∀ n : ℕ,polynomialFilter (1+D*Ac) Y (n:ℤ)=
        polynomialFilter (D*Bc) U (n:ℤ)+w (n:ℤ)) →
      ∃ ξ : ℕ → Fin (r+1) → ℝ,∃ Cξ : ℝ,0≤Cξ ∧
        (∀ n : ℕ,‖WithLp.toLp 2 (ξ n)‖≤Cξ*ρ^n) ∧
        ∀ (Yr Ur : ℤ → ℝ),
        (∀ t : ℤ,t<0 → Yr t=0) → (∀ t : ℤ,t<0 → Ur t=0) →
        polynomialFilter (1+D*Ac) Yr=polynomialFilter (D*Bc) Ur →
        ∀ (N T : ℕ) (prior : Matrix (Fin (r+1)) (Fin (k+1)) ℝ),
        let qsig:=polynomialFilter Bc U-polynomialFilter Ac Y
        let qr:=polynomialFilter Bc Ur-polynomialFilter Ac Yr
        let h:=retainedRecord (-(k:ℤ)) (N:ℤ) qsig
        let ref:=retainedRecord 0 (T:ℤ) qr
        let g:=fun t : ℤ=>linearNoiseRun F c (fun j (_ : Unit)=>w (j:ℤ)) t.toNat ()+ξ t.toNat
        prior+
          (∑ t∈Finset.Ico (0:ℤ) (N:ℤ),Matrix.vecMulVec
            (fun i : Fin (r+1)=>(Γᵀ*ᵥsignalRegressor p q Y U t) (Sum.inl i))
            (fun i : Fin (k+1)=>(Γᵀ*ᵥsignalRegressor p q Y U t) (Sum.inr i)))+
          (∑ t∈Finset.Ico (0:ℤ) (T:ℤ),Matrix.vecMulVec
            (fun i : Fin (r+1)=>(Γᵀ*ᵥsignalRegressor p q Yr Ur t) (Sum.inl i))
            (fun i : Fin (k+1)=>(Γᵀ*ᵥsignalRegressor p q Yr Ur t) (Sum.inr i)))=
          realRecordCross h cP (k+1)+realRecordCross ref cP (k+1)+
            (prior+∑ t∈Finset.Ico (0:ℤ) (N:ℤ),Matrix.vecMulVec (g t) (fun i : Fin (k+1)=>qsig (t-(i:ℤ))))+
            (-recordCrossRows h cP k (Finset.Ico (-(k:ℤ)) 0)-
              recordCrossRows h cP k (Finset.Ico (N:ℤ) ((N:ℤ)+(k:ℤ)))-
              recordCrossRows ref cP k (Finset.Ico (T:ℤ) ((T:ℤ)+(k:ℤ)))) := by
  dsimp only
  have hBc:= (factored_minimum_phase B D Bc hFB hmin).2
  obtain ⟨cinv,h0,hs,hgeom,hinv⟩:=minimum_phase_causal_inverse Bc hBc
  obtain ⟨ρ,hρ,hρ1,hdecomp⟩:=source_actual_strong_decomposition p q r k D Ac Bc B hp hFB hmin hAc hA hB hsize S hS W hW cP hcP
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro Y U w hplant
  obtain ⟨ξ,Cξ,hCξ,hrows,hξ⟩:=hdecomp Y U w hplant
  refine ⟨ξ,Cξ,hCξ,hξ,?_⟩
  intro Yr Ur hYr hUr hrefplant N T prior
  apply actual_source_cross_record_identity p q (r+1) k D Ac Bc hAc hA hB hsize S hS W cinv hinv cP hcP
    Y U Yr Ur hYr hUr hrefplant N T
    (fun t=>linearNoiseRun
      (CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix (Polynomial.toFn (r+1) Bc)))
      ((-W)*ᵥCanonicalNoise.inputImpulse (Polynomial.toFn (r+1) Bc))
      (fun j (_ : Unit)=>w (j:ℤ)) t.toNat ()+ξ t.toNat)
  intro n i
  rw [←actual_gamma_strong_row,hrows]
  simp only [Int.toNat_natCast,Pi.add_apply]
  ring

end GramCov.RecordMeasure
