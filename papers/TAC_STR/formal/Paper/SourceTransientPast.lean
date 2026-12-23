import Paper.RecordTransientHistory
import Paper.SourceDecomposition
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real Matrix Polynomial PowerSeries
open GramCov.SourceWeak GramCov.RecordMeasure
open scoped BigOperators
namespace GramCov.InitialTransient

theorem source_strong_transient_past (p q a k : ℕ) (D Ac Bc : ℝ[X]) (hp : 1≤p)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z Bc≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : (a+1)+k+1=p+q)
    (S : (Fin (a+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ)))
    (hS : (numeratorCoefficientMap p q (a+1) Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W) (cP : Fin (a+1)→ℕ→ℝ)
    (hcP : ∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(sourceWhitenedTransferNumerator p q (a+1) D S W i:PowerSeries ℝ))
    (Y U w Y' U' w' : ℤ→ℝ)
    (hY : ∀t : ℤ,t<0→Y t=Y' t) (hU : ∀t : ℤ,t<0→U t=U' t) (hw : ∀t : ℤ,t<0→w t=w' t)
    (hplant : ∀n : ℕ,polynomialFilter (1+D*Ac) Y (n:ℤ)=polynomialFilter (D*Bc) U (n:ℤ)+w (n:ℤ))
    (hplant' : ∀n : ℕ,polynomialFilter (1+D*Ac) Y' (n:ℤ)=polynomialFilter (D*Bc) U' (n:ℤ)+w' (n:ℤ)) :
    let Γ:=LinearMap.toMatrix' ((fullCoordinateMap p q (a+1) k Ac Bc S).comp
      (Matrix.toLin' (strongWhiteningBlock (a+1) (k+1) W)))
    let F:=CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix (Polynomial.toFn (a+1) Bc))
    let c:=(-W)*ᵥCanonicalNoise.inputImpulse (Polynomial.toFn (a+1) Bc)
    ∀n : ℕ,∀i : Fin (a+1),
      (Γᵀ*ᵥsignalRegressor p q Y U (n:ℤ)) (Sum.inl i)-linearNoiseRun F c (fun j (_ : Unit)=>w (j:ℤ)) n () i-
        preservedResponse (-(k:ℤ)) (polynomialFilter Bc U-polynomialFilter Ac Y) (cP i) (n:ℤ)=
      (Γᵀ*ᵥsignalRegressor p q Y' U' (n:ℤ)) (Sum.inl i)-linearNoiseRun F c (fun j (_ : Unit)=>w' (j:ℤ)) n () i-
        preservedResponse (-(k:ℤ)) (polynomialFilter Bc U'-polynomialFilter Ac Y') (cP i) (n:ℤ) := by
  dsimp only
  obtain ⟨cinv,h0,hs,hgeom,hinv⟩:=minimum_phase_causal_inverse Bc hmin
  have hdegree : Bc.natDegree<a+1:=by omega
  have hB0 : Bc.coeff 0≠0:=by
    intro hz
    apply hmin 0 (by simp)
    rw [←Polynomial.coeff_zero_eq_aeval_zero',hz,map_zero]
  intro n i
  let β:=Wᵀ*ᵥPi.single i (1:ℝ)
  let f:=fun t=>signedParameterEquiv p q (S β) ⬝ᵥsignalRegressor p q Y U t
  let f':=fun t=>signedParameterEquiv p q (S β) ⬝ᵥsignalRegressor p q Y' U' t
  let qs:=polynomialFilter Bc U-polynomialFilter Ac Y
  let qs':=polynomialFilter Bc U'-polynomialFilter Ac Y'
  let res:=plantHistoryResidual D Ac Bc Y U w
  let res':=plantHistoryResidual D Ac Bc Y' U' w'
  have hf : ∀t : ℤ,t<0→f t=f' t:=by
    intro t ht
    have hh : signalRegressor p q Y U t=signalRegressor p q Y' U' t:=by
      funext j
      cases j with
      | inl j=>exact hY _ (by omega)
      | inr j=>exact hU _ (by omega)
    simp only [f,f',hh]
  have hq : ∀t : ℤ,t<0→qs t=qs' t:=by
    intro t ht
    simp only [qs,qs',Pi.sub_apply,polynomial_filter_past Bc U U' hU t ht,polynomial_filter_past Ac Y Y' hY t ht]
  have hr : ∀t : ℤ,t<0→ res t=res' t:=by
    intro t ht
    simp only [res,res',plantHistoryResidual,Pi.sub_apply,polynomial_filter_past (1+D*Ac) Y Y' hY t ht,
      polynomial_filter_past (D*Bc) U U' hU t ht,hw t ht]
  have h0r : ∀j : ℕ,res (j:ℤ)=0:=fun j=>history_residual_zero_at D Ac Bc Y U w (j:ℤ) (hplant j)
  have h0r' : ∀j : ℕ,res' (j:ℤ)=0:=fun j=>history_residual_zero_at D Ac Bc Y' U' w' (j:ℤ) (hplant' j)
  have heq : ∀j : ℕ,polynomialFilter Bc f (j:ℤ)=
      polynomialFilter (sourceWhitenedTransferNumerator p q (a+1) D S W i) qs (j:ℤ)-
        polynomialFilter (Polynomial.X*Polynomial.ofFn (a+1) β) w (j:ℤ)-
        polynomialFilter (Polynomial.X*Polynomial.ofFn (a+1) β) res (j:ℤ):=by
    intro j
    exact congrFun (canonical_strong_filter_with_history p q (a+1) k D Ac Bc hAc hA hB hsize S hS Y U w β) (j:ℤ)
  have heq' : ∀j : ℕ,polynomialFilter Bc f' (j:ℤ)=
      polynomialFilter (sourceWhitenedTransferNumerator p q (a+1) D S W i) qs' (j:ℤ)-
        polynomialFilter (Polynomial.X*Polynomial.ofFn (a+1) β) w' (j:ℤ)-
        polynomialFilter (Polynomial.X*Polynomial.ofFn (a+1) β) res' (j:ℤ):=by
    intro j
    exact congrFun (canonical_strong_filter_with_history p q (a+1) k D Ac Bc hAc hA hB hsize S hS Y' U' w' β) (j:ℤ)
  have hh:=record_transient_same_past Bc (sourceWhitenedTransferNumerator p q (a+1) D S W i)
    (Polynomial.X*Polynomial.ofFn (a+1) β) cinv (cP i) hinv (hcP i) (-(k:ℤ)) (by omega)
    f qs w res f' qs' w' res' hf hq hw hr h0r h0r' heq heq' n
  have hn:=actual_whitened_noise_state_row Bc hdegree hB0 W hW cinv hinv (fun j=>w (j:ℤ)) n i
  have hn':=actual_whitened_noise_state_row Bc hdegree hB0 W hW cinv hinv (fun j=>w' (j:ℤ)) n i
  rw [actual_gamma_strong_row,actual_gamma_strong_row]
  dsimp only at hn hn'
  dsimp only [f,f',β,qs,qs'] at hh
  linarith only [hh,hn,hn']
end GramCov.InitialTransient
