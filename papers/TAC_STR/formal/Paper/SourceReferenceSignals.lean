import Paper.ReferencePhysical
import Paper.FrozenSignal
set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix GramCov.SourceWeak Paper002.Moment GramCov.FrozenTracking
open scoped BigOperators
open Paper002.Moment.BurstWindow

theorem fixed_output_negative (p q : ℕ) (truth θ : Paper002.Vec (p+(q+1))) (r w : ℕ → ℝ)
    (t : ℤ) (ht : t<0) : fixedOutputSignal p q truth θ r w t=0 := by
  cases t with
  | ofNat n => change (n:ℤ)<0 at ht;omega
  | negSucc n => rfl

theorem fixed_input_negative (p q : ℕ) (truth θ : Paper002.Vec (p+(q+1))) (r w : ℕ → ℝ)
    (t : ℤ) (ht : t<0) : fixedInputSignal p q truth θ r w t=0 := by
  cases t with
  | ofNat n => change (n:ℤ)<0 at ht;omega
  | negSucc n => rfl

theorem actual_true_reference_output (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (r : ℕ → ℝ) (hgain : truth (Fin.natAdd p 0)≠0) (n : ℕ) :
    fixedOutputSignal p q truth truth r 0 (n:ℤ)=r n := by
  have hp:=fixed_signal_plant_equation p q truth truth r 0 n
  have hc:=fixed_signal_ce_equation p q truth truth r 0 hgain n
  rw [map_sub,map_one] at hp
  change fixedOutputSignal p q truth truth r 0 (n:ℤ)-
    polynomialFilter (impulseOutputPolynomial p q truth) (fixedOutputSignal p q truth truth r 0) (n:ℤ)=
    polynomialFilter (impulseInputPolynomial p q truth) (fixedInputSignal p q truth truth r 0) (n:ℤ)+0 at hp
  linarith

theorem actual_true_reference_plant (p q : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (D Ac Bc : ℝ[X])
    (hA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hB : impulseInputPolynomial p q truth=D*Bc) (r : ℕ → ℝ) :
    polynomialFilter (1+D*Ac) (fixedOutputSignal p q truth truth r 0)=
      polynomialFilter (D*Bc) (fixedInputSignal p q truth truth r 0) := by
  funext t
  by_cases ht : 0≤t
  · obtain ⟨n,rfl⟩:=Int.eq_ofNat_of_zero_le ht
    have hp:=fixed_signal_plant_equation p q truth truth r 0 n
    simpa only [hA,hB,Pi.zero_apply,add_zero] using hp
  · rw [zero_prehistory_polynomial_filter _ _ (fixed_output_negative p q truth truth r 0) t (by omega),
      zero_prehistory_polynomial_filter _ _ (fixed_input_negative p q truth truth r 0) t (by omega)]

theorem actual_true_reference_strong_rows (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (D Ac Bc : ℝ[X])
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : Matrix (Fin m) (Fin m) ℝ) (cinv : ℕ → ℝ)
    (hinv : (Bc:PowerSeries ℝ)*PowerSeries.mk cinv=1)
    (cP : Fin m → ℕ → ℝ)
    (hcP : ∀ i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=
      (sourceWhitenedTransferNumerator p (q+1) m D S W i:PowerSeries ℝ))
    (r : ℕ → ℝ) :
    let Γ:=LinearMap.toMatrix' ((fullCoordinateMap p (q+1) m k Ac Bc S).comp
      (Matrix.toLin' (strongWhiteningBlock m (k+1) W)))
    let Y:=fixedOutputSignal p q truth truth r 0
    let U:=fixedInputSignal p q truth truth r 0
    ∀ t : ℤ,∀ i : Fin m,(Γᵀ*ᵥsignalRegressor p (q+1) Y U t) (Sum.inl i)=
      preservedResponse 0 (polynomialFilter Bc U-polynomialFilter Ac Y) (cP i) t := by
  exact actual_reference_strong_response p (q+1) m k D Ac Bc hAc hA hB hsize S hS W cinv hinv cP hcP
    (fixedOutputSignal p q truth truth r 0) (fixedInputSignal p q truth truth r 0)
    (fixed_output_negative p q truth truth r 0) (fixed_input_negative p q truth truth r 0)
    (actual_true_reference_plant p q truth D Ac Bc hmodelA hmodelB r)

end GramCov.RecordMeasure
