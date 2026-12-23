import Paper.SourceRecordInverse
import Paper.SourceRegressorError
import Paper.SourceCoordinateMatrix
set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix GramCov.SourceWeak Paper002.Moment GramCov.FrozenTracking
open scoped BigOperators
open Paper002.Moment.BurstWindow

noncomputable def causalSignal (w : ℕ → ℝ) (t : ℤ) : ℝ:=if 0≤t then w t.toNat else 0

theorem fixed_true_output (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (r w : ℕ → ℝ) (hb : truth (Fin.natAdd p 0)≠0) (n : ℕ) :
    fixedOutputSignal p q truth truth r w (n:ℤ)=r n+w n := by
  have hp:=fixed_signal_plant_equation p q truth truth r w n
  have hc:=fixed_signal_ce_equation p q truth truth r w hb n
  rw [map_sub,map_one] at hp
  change fixedOutputSignal p q truth truth r w (n:ℤ)-
    polynomialFilter (impulseOutputPolynomial p q truth) (fixedOutputSignal p q truth truth r w) (n:ℤ)=
    polynomialFilter (impulseInputPolynomial p q truth) (fixedInputSignal p q truth truth r w) (n:ℤ)+w n at hp
  linarith

theorem actual_fixed_plant_alltime (p q : ℕ) (truth θ : Paper002.Vec (p+(q+1)))
    (D Ac Bc : ℝ[X])
    (hA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hB : impulseInputPolynomial p q truth=D*Bc) (r w : ℕ → ℝ) :
    polynomialFilter (1+D*Ac) (fixedOutputSignal p q truth θ r w)=
      polynomialFilter (D*Bc) (fixedInputSignal p q truth θ r w)+causalSignal w := by
  funext t
  by_cases ht : 0≤t
  · obtain ⟨n,rfl⟩:=Int.eq_ofNat_of_zero_le ht
    have hp:=fixed_signal_plant_equation p q truth θ r w n
    simpa only [hA,hB,Pi.add_apply,causalSignal,Int.natCast_nonneg,if_true,Int.toNat_natCast] using hp
  · rw [zero_prehistory_polynomial_filter _ _ (fixed_output_negative p q truth θ r w) t (by omega)]
    change 0=polynomialFilter (D*Bc) (fixedInputSignal p q truth θ r w) t+causalSignal w t
    rw [zero_prehistory_polynomial_filter _ _ (fixed_input_negative p q truth θ r w) t (by omega)]
    simp only [causalSignal,if_neg ht,add_zero]

theorem true_noise_weak_signal_zero (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (D Ac Bc : ℝ[X])
    (hA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hB : impulseInputPolynomial p q truth=D*Bc)
    (hD : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z D≠0)
    (hb : truth (Fin.natAdd p 0)≠0) (w : ℕ → ℝ) :
    polynomialFilter Bc (fixedInputSignal p q truth truth 0 w)-
      polynomialFilter Ac (fixedOutputSignal p q truth truth 0 w)=0 := by
  obtain ⟨cinv,h0,hs,hgeom,hinv⟩:=minimum_phase_causal_inverse D hD
  have hp:=actual_fixed_plant_alltime p q truth truth D Ac Bc hA hB 0 w
  have he:=polynomial_filter_feedback_identity D Ac Bc _ _ _ hp
  have hy : fixedOutputSignal p q truth truth 0 w=causalSignal w := by
    funext t
    by_cases ht : 0≤t
    · obtain ⟨n,rfl⟩:=Int.eq_ofNat_of_zero_le ht
      rw [fixed_true_output p q truth 0 w hb]
      simp only [Pi.zero_apply,zero_add,causalSignal,Int.natCast_nonneg,if_true,Int.toNat_natCast]
    · rw [fixed_output_negative p q truth truth 0 w t (by omega)]
      simp only [causalSignal,if_neg ht]
  have he0 : polynomialFilter D (polynomialFilter Bc (fixedInputSignal p q truth truth 0 w)-
      polynomialFilter Ac (fixedOutputSignal p q truth truth 0 w))=0 :=
    he.trans (by rw [hy,sub_self])
  apply causal_polynomial_solution_unique D cinv hinv
  · intro t ht
    simp only [Pi.sub_apply,zero_prehistory_polynomial_filter _ _ (fixed_input_negative p q truth truth 0 w) t ht,
      zero_prehistory_polynomial_filter _ _ (fixed_output_negative p q truth truth 0 w) t ht,sub_self]
  · intro t ht
    rfl
  · intro n
    rw [congrFun he0 (n:ℤ),map_zero]

theorem causal_source_noise_strong_row (p q r k : ℕ) (D Ac Bc : ℝ[X])
    (hp : 1≤p) (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : (r+1)+k+1=p+q)
    (S : (Fin (r+1) → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q (r+1) Ac Bc).comp S=LinearMap.id)
    (W : Matrix (Fin (r+1)) (Fin (r+1)) ℝ) (hW : IsUnit W)
    (cinv : ℕ → ℝ) (hinv : (Bc:PowerSeries ℝ)*PowerSeries.mk cinv=1)
    (Y U w : ℤ → ℝ)
    (hY : ∀ t : ℤ,t<0 → Y t=0) (hU : ∀ t : ℤ,t<0 → U t=0)
    (hw : ∀ t : ℤ,t<0 → w t=0)
    (hplant : polynomialFilter (1+D*Ac) Y=polynomialFilter (D*Bc) U+w)
    (hq : polynomialFilter Bc U-polynomialFilter Ac Y=0) (n : ℕ) (i : Fin (r+1)) :
    let Γ:=LinearMap.toMatrix' ((fullCoordinateMap p q (r+1) k Ac Bc S).comp
      (Matrix.toLin' (strongWhiteningBlock (r+1) (k+1) W)))
    let b:=Polynomial.toFn (r+1) Bc
    (Γᵀ*ᵥsignalRegressor p q Y U (n:ℤ)) (Sum.inl i)=
      linearNoiseRun (CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix b))
        ((-W)*ᵥCanonicalNoise.inputImpulse b) (fun j (_ : Unit)=>w (j:ℤ)) n () i := by
  dsimp only
  rw [actual_gamma_strong_row]
  let β:=Wᵀ*ᵥPi.single i (1:ℝ)
  let f:=fun t=>signedParameterEquiv p q (S β) ⬝ᵥsignalRegressor p q Y U t
  let N : ℝ[X]:=X*Polynomial.ofFn (r+1) β
  have hnum:=canonical_strong_numerator p q (r+1) k Ac Bc hAc hA hB hsize S hS β
  have hstrong:=polynomial_filter_strong_identity D Ac Bc
    (outputIncrement p (S β).1) (Polynomial.ofFn q (S β).2) N Y U w hplant hnum
  rw [hq,map_zero,zero_sub] at hstrong
  have hfpre:=physical_projection_zero_prehistory p q (S β) Y U hY hU
  have hs : (Bc:PowerSeries ℝ)*PowerSeries.mk (fun j : ℕ=>f (j:ℤ))=
      -((N:PowerSeries ℝ)*PowerSeries.mk (fun j : ℕ=>w (j:ℤ))) := by
    ext j
    rw [map_neg,←zero_prehistory_filter_series Bc f hfpre,←zero_prehistory_filter_series N w hw]
    have hh:=congrFun hstrong (j:ℤ)
    simpa only [f,physical_regressor_filter_pairing,Pi.add_apply,Pi.neg_apply] using hh
  have hleft : PowerSeries.mk cinv*(Bc:PowerSeries ℝ)=1 := by rw [mul_comm,hinv]
  have hh:=congrArg (fun Z : PowerSeries ℝ=>PowerSeries.mk cinv*Z) hs
  dsimp only at hh
  rw [←mul_assoc,hleft,one_mul,mul_neg] at hh
  have hn:=congrArg (PowerSeries.coeff n) hh
  simp only [PowerSeries.coeff_mk,map_neg] at hn
  have hBc0 : Bc.coeff 0≠0 := by
    intro hz
    have hh:=congrArg PowerSeries.constantCoeff hinv
    simp only [map_mul,map_one,Polynomial.constantCoeff_coe,hz,zero_mul] at hh
    norm_num at hh
  exact hn.trans (actual_whitened_noise_state_row Bc (by omega) hBc0 W hW cinv hinv (fun j=>w (j:ℤ)) n i)


theorem actual_true_noise_coordinate_state (p q r k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (D Ac Bc B : ℝ[X]) (hp : 1≤p)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc) (hFB : B=D*Bc)
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (hb : truth (Fin.natAdd p 0)≠0) (hAc : Ac.coeff 0=0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (hsize : (r+1)+k+1=p+(q+1))
    (S : (Fin (r+1) → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) (r+1) Ac Bc).comp S=LinearMap.id)
    (W : Matrix (Fin (r+1)) (Fin (r+1)) ℝ) (hW : IsUnit W) (w : ℕ → ℝ) (n : ℕ) :
    let Γ:=LinearMap.toMatrix' ((fullCoordinateMap p (q+1) (r+1) k Ac Bc S).comp
      (Matrix.toLin' (strongWhiteningBlock (r+1) (k+1) W)))
    let b:=Polynomial.toFn (r+1) Bc
    let z:=linearNoiseRun (CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix b))
      ((-W)*ᵥCanonicalNoise.inputImpulse b) (fun j (_ : Unit)=>w j) n ()
    Γᵀ*ᵥsignalRegressor p (q+1) (fixedOutputSignal p q truth truth 0 w)
      (fixedInputSignal p q truth truth 0 w) (n:ℤ)=Sum.elim z (0:Fin (k+1) → ℝ) := by
  dsimp only
  have hD:=(factored_minimum_phase B D Bc hFB hmin).1
  have hBc:=(factored_minimum_phase B D Bc hFB hmin).2
  obtain ⟨cinv,h0,hs,hgeom,hinv⟩:=minimum_phase_causal_inverse Bc hBc
  have hq:=true_noise_weak_signal_zero p q truth D Ac Bc hmodelA hmodelB hD hb w
  ext i
  cases i with
  | inl i=>
    have hh:=causal_source_noise_strong_row p (q+1) r k D Ac Bc hp hAc hA hB hsize S hS W hW cinv hinv
      (fixedOutputSignal p q truth truth 0 w) (fixedInputSignal p q truth truth 0 w) (causalSignal w)
      (fixed_output_negative p q truth truth 0 w) (fixed_input_negative p q truth truth 0 w)
      (fun t ht=>by simp only [causalSignal,if_neg (show ¬0≤t by omega)])
      (actual_fixed_plant_alltime p q truth truth D Ac Bc hmodelA hmodelB 0 w) hq n i
    simpa only [causalSignal,Int.natCast_nonneg,if_true,Int.toNat_natCast,Sum.elim_inl] using hh
  | inr i=>
    rw [actual_gamma_weak_rows p (q+1) (r+1) k Ac Bc hAc hA hB S W,hq]
    rfl

theorem source_fixed_regressor_coordinate_reindex (p q m k : ℕ) (truth θ : Paper002.Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : Matrix (Fin m) (Fin m) ℝ) (r w : ℕ → ℝ) (n : ℕ) :
    let Γ:=LinearMap.toMatrix' ((fullCoordinateMap p (q+1) m k Ac Bc S).comp
      (Matrix.toLin' (strongWhiteningBlock m (k+1) W)))
    let φ:=Γᵀ*ᵥsignalRegressor p (q+1) (fixedOutputSignal p q truth θ r w)
      (fixedInputSignal p q truth θ r w) (n:ℤ)
    (GramCov.LocalEnergy.sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*ᵥ
      Paper002.closedPhi p q (fixedStateRun p q truth θ r w n) (r n)=
        Fin.append (fun i=>φ (Sum.inl i)) (fun i=>φ (Sum.inr i)) := by
  dsimp only
  rw [fixed_regressor_signal_coordinates,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin']
  ext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
    simp only [GramCov.LocalEnergy.sourceCoordinateMatrix,Matrix.mulVec,Matrix.transpose_apply,dotProduct,
      Fin.sum_univ_add,Fintype.sum_sum_type,finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd,Fin.append_left,Fin.append_right,signalRegressor,
      Sum.elim_inl,Sum.elim_inr]

theorem actual_true_noise_physical_coordinates (p q r k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (D Ac Bc B : ℝ[X]) (hp : 1≤p)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc) (hFB : B=D*Bc)
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (hb : truth (Fin.natAdd p 0)≠0) (hAc : Ac.coeff 0=0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (hsize : (r+1)+k+1=p+(q+1))
    (S : (Fin (r+1) → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) (r+1) Ac Bc).comp S=LinearMap.id)
    (W : Matrix (Fin (r+1)) (Fin (r+1)) ℝ) (hW : IsUnit W) (w : ℕ → ℝ) (n : ℕ) :
    let b:=Polynomial.toFn (r+1) Bc
    let z:=linearNoiseRun (CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix b))
      ((-W)*ᵥCanonicalNoise.inputImpulse b) (fun j (_ : Unit)=>w j) n ()
    (GramCov.LocalEnergy.sourceCoordinateMatrix p q (r+1) k Ac Bc S W)ᵀ*ᵥ
      Paper002.closedPhi p q (fixedStateRun p q truth truth 0 w n) 0=Fin.append z (0:Fin (k+1) → ℝ) := by
  dsimp only
  have hh:=source_fixed_regressor_coordinate_reindex p q (r+1) k truth truth Ac Bc S W 0 w n
  dsimp only at hh
  simp only [Pi.zero_apply] at hh
  rw [hh,actual_true_noise_coordinate_state p q r k truth D Ac Bc B hp hmodelA hmodelB hFB hmin hb hAc hA hB hsize S hS W hW]
  rfl

end GramCov.RecordMeasure
