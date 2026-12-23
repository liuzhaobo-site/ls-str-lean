import Paper.SourceRecordBlocks
import Paper.RecordApplication
import Paper.EuclideanOperator

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace GramCov.RecordMeasure
open Polynomial Matrix GramCov.RLS GramCov.SourceWeak Paper002.Moment
open scoped BigOperators

theorem source_ideal_noise_invisible_iff (p q k : ℕ) (Ac Bc dA dB : ℝ[X])
    (hcop : IsCoprime Ac Bc) (hBc : Bc≠0)
    (hdegA : dA.natDegree≤p) (hdegB : dB.natDegree<q)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q)
    (cinv : ℕ → ℝ) (hinv : (Bc:PowerSeries ℝ)*PowerSeries.mk cinv=1) :
    (∀ w : PowerSeries ℝ,∀ n : ℕ,PowerSeries.coeff n
      (-(PowerSeries.mk cinv*((Bc*dA-Ac*dB:ℝ[X]):PowerSeries ℝ)*w))=0) ↔
      ∃g : Fin (k+1) → ℝ,dA=Ac*Polynomial.ofFn (k+1) g ∧
        dB=Bc*Polynomial.ofFn (k+1) g := by
  rw [←finite_numerator_kernel p q k Ac Bc dA dB hcop hBc hdegA hdegB htight]
  constructor
  · intro h
    have he : -(PowerSeries.mk cinv*((Bc*dA-Ac*dB:ℝ[X]):PowerSeries ℝ))=0 := by
      ext n
      simpa only [mul_one,map_zero] using h 1 n
    have he' : PowerSeries.mk cinv*((Bc*dA-Ac*dB:ℝ[X]):PowerSeries ℝ)=0 :=
      neg_eq_zero.mp he
    have hx:=congrArg (fun F : PowerSeries ℝ=>(Bc:PowerSeries ℝ)*F) he'
    dsimp only at hx
    rw [←mul_assoc,hinv,one_mul,mul_zero] at hx
    ext n
    have hn:=congrArg (PowerSeries.coeff n) hx
    simpa only [Polynomial.coeff_coe,map_zero] using hn
  · intro he w n
    simp only [he,Polynomial.coe_zero,mul_zero,neg_zero,zero_mul,map_zero]

theorem source_canonical_homogeneous_decay (r : ℕ) (Bc : ℝ[X])
    (hdegree : Bc.natDegree<r+1)
    (hmin : ∀z : ℂ,‖z‖≤1 → (Bc.map Complex.ofRealHom).eval z≠0)
    (W : GramCov.RLS.Mat (r+1)) (hW : IsUnit W) :
    let F:=CanonicalNoise.conjugateState (-W)
      (CanonicalNoise.companionMatrix (Polynomial.toFn (r+1) Bc))
    ∃ρ : ℝ,0<ρ ∧ ρ<1 ∧ ∀x : Vec (r+1),∃C : ℝ,0≤C ∧
      ∀n : ℕ,‖WithLp.toLp 2 (F^n*ᵥx)‖≤C*ρ^n := by
  dsimp only
  have hp : Polynomial.ofFn (r+1) (Polynomial.toFn (r+1) Bc)=Bc:=
    Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hdegree
  obtain ⟨K,ρ,hK,hρ,hρ1,hdec⟩:=CanonicalNoise.companion_geometric_decay
    (Polynomial.toFn (r+1) Bc) (by simpa only [hp] using hmin)
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro x
  obtain ⟨y,rfl⟩:=Matrix.mulVec_surjective_iff_isUnit.mpr hW.neg x
  refine ⟨‖euclideanOperator (-W)‖*K*coordinateAbs y,by
    exact mul_nonneg (mul_nonneg (norm_nonneg _) hK.le)
      (Finset.sum_nonneg (fun i _=>abs_nonneg _)),?_⟩
  intro n
  rw [CanonicalNoise.conjugate_power (-W) _ hW.neg]
  have hn:=(euclideanOperator (-W)).le_opNorm
    (WithLp.toLp 2 ((CanonicalNoise.companionMatrix (Polynomial.toFn (r+1) Bc))^n*ᵥy))
  rw [euclidean_operator_apply] at hn
  exact hn.trans ((mul_le_mul_of_nonneg_left (hdec y n) (norm_nonneg _)).trans_eq (by ring))

theorem source_complete_strong_weak_coordinates (p q r k : ℕ) (D Ac Bc B : ℝ[X])
    (hp : 1≤p) (hFB : B=D*Bc)
    (hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q)
    (hsize : (r+1)+k+1=p+q) (v : ℝ) (hv : 0<v) :
    ∃S : (Fin (r+1) → ℝ) →ₗ[ℝ] ((Fin p → ℝ)×(Fin q → ℝ)),
    ∃W : GramCov.RLS.Mat (r+1),
    ∃Γe : (Fin (r+1) ⊕ Fin (k+1) → ℝ) ≃ₗ[ℝ] (Fin p ⊕ Fin q → ℝ),
    ∃cP : Fin (r+1) → ℕ → ℝ,
      (numeratorCoefficientMap p q (r+1) Ac Bc).comp S=LinearMap.id ∧ IsUnit W ∧
      Γe.toLinearMap=(fullCoordinateMap p q (r+1) k Ac Bc S).comp
        (Matrix.toLin' (strongWhiteningBlock (r+1) (k+1) W)) ∧
      (∀i,Summable (fun n=>|cP i n|)) ∧
      (∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=
        (sourceWhitenedTransferNumerator p q (r+1) D S W i:PowerSeries ℝ)) ∧
      let Γ:=LinearMap.toMatrix' Γe.toLinearMap
      let F:=CanonicalNoise.conjugateState (-W)
        (CanonicalNoise.companionMatrix (Polynomial.toFn (r+1) Bc))
      let c:=(-W)*ᵥCanonicalNoise.inputImpulse (Polynomial.toFn (r+1) Bc)
      (∀x : Vec (r+1),(∀a<r+1,x ⬝ᵥ(F^a*ᵥc)=0) → x=0) ∧
      (∀i,Summable (fun n=>|(F^n*ᵥc) i|)) ∧
      v • CanonicalNoise.impulseCovariance (fun n=>F^n*ᵥc)=1 ∧
      Filter.Tendsto (fun n=>v • (∑a∈Finset.range n,vecMulVec (F^a*ᵥc) (F^a*ᵥc)))
        Filter.atTop (nhds (1:GramCov.RLS.Mat (r+1))) ∧
      (∃ρ : ℝ,0<ρ ∧ ρ<1 ∧ ∀x : Vec (r+1),∃C : ℝ,0≤C ∧
        ∀n : ℕ,‖WithLp.toLp 2 (F^n*ᵥx)‖≤C*ρ^n) ∧
      ∃ρ : ℝ,0<ρ ∧ ρ<1 ∧ ∀Y U w reference residual : ℤ → ℝ,
        (∀n : ℕ,polynomialFilter (1+D*Ac) Y (n:ℤ)=
          polynomialFilter (D*Bc) U (n:ℤ)+w (n:ℤ)) →
        (∀n : ℕ,Y (n:ℤ)=reference (n:ℤ)+residual (n:ℤ)+w (n:ℤ)) →
        ∃ξ : ℕ → Vec (r+1),∃C : ℝ,0≤C ∧
          (∀n : ℕ,polynomialFilter D (polynomialFilter Bc U-polynomialFilter Ac Y) (n:ℤ)=
            reference (n:ℤ)+residual (n:ℤ)) ∧
          (∀n : ℕ,∀i : Fin (k+1),(Γᵀ*ᵥsignalRegressor p q Y U (n:ℤ)) (Sum.inr i)=
            (polynomialFilter Bc U-polynomialFilter Ac Y) ((n:ℤ)-(i:ℤ))) ∧
          (∀n : ℕ,∀i : Fin (r+1),(Γᵀ*ᵥsignalRegressor p q Y U (n:ℤ)) (Sum.inl i)=
            linearNoiseRun F c (fun j (_ : Unit)=>w (j:ℤ)) n () i+
              preservedResponse (-(k:ℤ)) (polynomialFilter Bc U-polynomialFilter Ac Y) (cP i) (n:ℤ)+ξ n i) ∧
          ∀n : ℕ,‖WithLp.toLp 2 (ξ n)‖≤C*ρ^n := by
  classical
  have hBcmin:=(factored_minimum_phase B D Bc hFB hmin).2
  have hBcmap : ∀z : ℂ,‖z‖≤1 → (Bc.map Complex.ofRealHom).eval z≠0 := by
    simpa only [Polynomial.eval_map,Polynomial.aeval_def] using hBcmin
  obtain ⟨S,hS,_,_⟩:=exists_canonical_strong_weak_coordinates p q (r+1) k Ac Bc
    hcop hAc hBc hA hB htight hsize
  have hdegree : Bc.natDegree<r+1:=by omega
  obtain ⟨W,hW,hReach,hL1,hCov,hLimit,hRun⟩:=
    CanonicalNoise.polynomial_companion_realization.{0} Bc hdegree hBcmap v hv
  let L:=(fullCoordinateMap p q (r+1) k Ac Bc S).comp
    (Matrix.toLin' (strongWhiteningBlock (r+1) (k+1) W))
  let Γe:=LinearEquiv.ofBijective L (whitened_coordinate_bijective (r+1) (k+1) _ _
    (full_coordinate_bijective p q (r+1) k Ac Bc hcop hAc hBc hA hB htight hsize S hS) W hW)
  obtain ⟨cP,hcPabs,hcPgeom,hcP,_⟩:=source_rational_record_representation
    (d:=k+1) (sourceWhitenedTransferNumerator p q (r+1) D S W) Bc hBcmin
  obtain ⟨ρ,hρ,hρ1,hDecomp⟩:=source_actual_strong_decomposition p q r k D Ac Bc B hp hFB hmin
    hAc hA hB hsize S hS W hW cP hcP
  refine ⟨S,W,Γe,cP,hS,hW,rfl,hcPabs,hcP,hReach,hL1,hCov,hLimit,
    source_canonical_homogeneous_decay r Bc hdegree hBcmap W hW,ρ,hρ,hρ1,?_⟩
  intro Y U w reference residual hplant hfeedback
  obtain ⟨ξ,C,hC,hRows,hξ⟩:=hDecomp Y U w hplant
  refine ⟨ξ,C,hC,?_,?_,hRows,hξ⟩
  · intro n
    have h:=congrFun (polynomial_feedback_with_history_residual D Ac Bc Y U w) (n:ℤ)
    simp only [Pi.sub_apply] at h
    rw [history_residual_zero_at D Ac Bc Y U w (n:ℤ) (hplant n)] at h
    simp only [sub_zero] at h
    rw [h,hfeedback n]
    ring
  · intro n i
    exact actual_gamma_weak_rows p q (r+1) k Ac Bc hAc hA hB S W Y U (n:ℤ) i

theorem source_original_coordinate_structure (p q r k : ℕ) (D Ac Bc B : ℝ[X])
    (hp : 1≤p) (hFB : B=D*Bc)
    (hmin : ∀z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (hcop : IsCoprime Ac Bc) (hAc : Ac.coeff 0=0) (hBc : Bc≠0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q)
    (htight : (Ac≠0 ∧ Ac.natDegree+k=p) ∨ Bc.natDegree+k+1=q)
    (hsize : (r+1)+k+1=p+q) (v : ℝ) (hv : 0<v) :
    (∀dA dB : ℝ[X],dA.natDegree≤p → dB.natDegree<q →
      ((∀w : PowerSeries ℝ,∀n : ℕ,PowerSeries.coeff n
        (-((Bc:PowerSeries ℝ)⁻¹*((Bc*dA-Ac*dB:ℝ[X]):PowerSeries ℝ)*w))=0) ↔
        ∃g : Fin (k+1) → ℝ,dA=Ac*Polynomial.ofFn (k+1) g ∧
          dB=Bc*Polynomial.ofFn (k+1) g)) ∧
    ∃S : (Fin (r+1) → ℝ) →ₗ[ℝ] ((Fin p → ℝ)×(Fin q → ℝ)),
    ∃W : GramCov.RLS.Mat (r+1),
    ∃Γe : (Fin (r+1) ⊕ Fin (k+1) → ℝ) ≃ₗ[ℝ] (Fin p ⊕ Fin q → ℝ),
    ∃cP : Fin (r+1) → ℕ → ℝ,
      (numeratorCoefficientMap p q (r+1) Ac Bc).comp S=LinearMap.id ∧ IsUnit W ∧
      Γe.toLinearMap=(fullCoordinateMap p q (r+1) k Ac Bc S).comp
        (Matrix.toLin' (strongWhiteningBlock (r+1) (k+1) W)) ∧
      (∀i,Summable (fun n=>|cP i n|)) ∧
      (∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=
        (sourceWhitenedTransferNumerator p q (r+1) D S W i:PowerSeries ℝ)) ∧
      let Γ:=LinearMap.toMatrix' Γe.toLinearMap
      let F:=CanonicalNoise.conjugateState (-W)
        (CanonicalNoise.companionMatrix (Polynomial.toFn (r+1) Bc))
      let c:=(-W)*ᵥCanonicalNoise.inputImpulse (Polynomial.toFn (r+1) Bc)
      (∀x : Vec (r+1),(∀a<r+1,x ⬝ᵥ(F^a*ᵥc)=0) → x=0) ∧
      (∀i,Summable (fun n=>|(F^n*ᵥc) i|)) ∧
      v • CanonicalNoise.impulseCovariance (fun n=>F^n*ᵥc)=1 ∧
      Filter.Tendsto (fun n=>v • (∑a∈Finset.range n,vecMulVec (F^a*ᵥc) (F^a*ᵥc)))
        Filter.atTop (nhds (1:GramCov.RLS.Mat (r+1))) ∧
      (∃ρ : ℝ,0<ρ ∧ ρ<1 ∧ ∀x : Vec (r+1),∃C : ℝ,0≤C ∧
        ∀n : ℕ,‖WithLp.toLp 2 (F^n*ᵥx)‖≤C*ρ^n) ∧
      ∃ρ : ℝ,0<ρ ∧ ρ<1 ∧ ∀Y U w reference residual : ℤ → ℝ,
        (∀n : ℕ,polynomialFilter (1+D*Ac) Y (n:ℤ)=
          polynomialFilter (D*Bc) U (n:ℤ)+w (n:ℤ)) →
        (∀n : ℕ,Y (n:ℤ)=reference (n:ℤ)+residual (n:ℤ)+w (n:ℤ)) →
        ∃ξ : ℕ → Vec (r+1),∃C : ℝ,0≤C ∧
          (∀n : ℕ,polynomialFilter D (polynomialFilter Bc U-polynomialFilter Ac Y) (n:ℤ)=
            reference (n:ℤ)+residual (n:ℤ)) ∧
          (∀n : ℕ,∀i : Fin (k+1),(Γᵀ*ᵥsignalRegressor p q Y U (n:ℤ)) (Sum.inr i)=
            (polynomialFilter Bc U-polynomialFilter Ac Y) ((n:ℤ)-(i:ℤ))) ∧
          (∀n : ℕ,∀i : Fin (r+1),(Γᵀ*ᵥsignalRegressor p q Y U (n:ℤ)) (Sum.inl i)=
            linearNoiseRun F c (fun j (_ : Unit)=>w (j:ℤ)) n () i+
              preservedResponse (-(k:ℤ)) (polynomialFilter Bc U-polynomialFilter Ac Y) (cP i) (n:ℤ)+ξ n i) ∧
          ∀n : ℕ,‖WithLp.toLp 2 (ξ n)‖≤C*ρ^n := by
  constructor
  · intro dA dB hdA hdB
    have hBcmin:=(factored_minimum_phase B D Bc hFB hmin).2
    obtain ⟨cinv,hzero,hsum,hdec,hinv⟩:=minimum_phase_causal_inverse Bc hBcmin
    have hi:=actual_inverse_series_identity Bc cinv hinv
    simpa only [hi] using source_ideal_noise_invisible_iff p q k Ac Bc dA dB hcop hBc hdA hdB htight cinv hinv
  · exact source_complete_strong_weak_coordinates p q r k D Ac Bc B hp hFB hmin hcop hAc hBc hA hB htight hsize v hv

end GramCov.RecordMeasure
