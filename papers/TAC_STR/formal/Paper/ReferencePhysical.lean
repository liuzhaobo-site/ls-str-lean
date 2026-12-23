import Paper.SourcePhysicalRecord
set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix GramCov.SourceWeak Paper002.Moment
open scoped BigOperators

theorem zero_prehistory_polynomial_filter (P : ℝ[X]) (f : ℤ → ℝ)
    (hf : ∀ t : ℤ,t<0 → f t=0) (t : ℤ) (ht : t<0) : polynomialFilter P f t=0 := by
  rw [polynomial_filter_coefficients]
  apply Finset.sum_eq_zero
  intro j hj
  rw [hf (t-(j:ℤ)) (by omega),mul_zero]

theorem causal_polynomial_solution_unique (B : ℝ[X]) (cinv : ℕ → ℝ)
    (hinv : (B:PowerSeries ℝ)*PowerSeries.mk cinv=1)
    (f g : ℤ → ℝ) (hf : ∀ t : ℤ,t<0 → f t=0) (hg : ∀ t : ℤ,t<0 → g t=0)
    (heq : ∀ n : ℕ,polynomialFilter B f (n:ℤ)=polynomialFilter B g (n:ℤ)) : f=g := by
  have hfn : nonnegativeHistory f=f := by
    funext t
    by_cases ht : 0≤t
    · simp only [nonnegativeHistory,if_pos ht]
    · simp only [nonnegativeHistory,if_neg ht,hf t (by omega)]
  have hgn : nonnegativeHistory g=g := by
    funext t
    by_cases ht : 0≤t
    · simp only [nonnegativeHistory,if_pos ht]
    · simp only [nonnegativeHistory,if_neg ht,hg t (by omega)]
  have hb : (B:PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ=>f (n:ℤ))=
      (B:PowerSeries ℝ)*PowerSeries.mk (fun n : ℕ=>g (n:ℤ)) := by
    ext n
    rw [←nonnegative_history_filter,←nonnegative_history_filter,hfn,hgn]
    exact heq n
  have hh:=congrArg (fun F : PowerSeries ℝ=>PowerSeries.mk cinv*F) hb
  have hinv' : PowerSeries.mk cinv*(B:PowerSeries ℝ)=1 := by rw [mul_comm,hinv]
  simp only [←mul_assoc,hinv',one_mul] at hh
  funext t
  by_cases ht : 0≤t
  · have hn:=congrArg (PowerSeries.coeff t.toNat) hh
    simpa only [PowerSeries.coeff_mk,Int.toNat_of_nonneg ht] using hn
  · rw [hf t (by omega),hg t (by omega)]

theorem actual_reference_weak_signal (D Ac Bc : ℝ[X]) (cinv cD : ℕ → ℝ)
    (hinv : (D:PowerSeries ℝ)*PowerSeries.mk cinv=1)
    (hcD : (D:PowerSeries ℝ)*PowerSeries.mk cD=1)
    (R U : ℤ → ℝ) (hR : ∀ t : ℤ,t<0 → R t=0) (hU : ∀ t : ℤ,t<0 → U t=0)
    (hplant : polynomialFilter (1+D*Ac) R=polynomialFilter (D*Bc) U) :
    polynomialFilter Bc U-polynomialFilter Ac R=preservedResponse 0 R cD := by
  have hq : polynomialFilter D (polynomialFilter Bc U-polynomialFilter Ac R)=R := by
    have hh:=polynomial_filter_feedback_identity D Ac Bc R U 0 (by simpa only [add_zero] using hplant)
    simpa only [sub_zero] using hh
  apply causal_polynomial_solution_unique D cinv hinv
  · intro t ht
    simp only [Pi.sub_apply,zero_prehistory_polynomial_filter Bc U hU t ht,
      zero_prehistory_polynomial_filter Ac R hR t ht,sub_self]
  · intro t ht
    exact preserved_response_before_start 0 R cD t ht
  · intro n
    rw [congrFun hq (n:ℤ),preserved_response_denominator 1 D R cD 0 (by simpa only [Polynomial.coe_one] using hcD)]
    simp only [polynomialFilter,map_one,Module.End.one_apply]
    exact (if_pos (Int.natCast_nonneg n)).symm

theorem physical_projection_zero_prehistory (p q : ℕ) (x : (Fin p → ℝ) × (Fin q → ℝ))
    (Y U : ℤ → ℝ) (hY : ∀ t : ℤ,t<0 → Y t=0) (hU : ∀ t : ℤ,t<0 → U t=0)
    (t : ℤ) (ht : t<0) : signedParameterEquiv p q x ⬝ᵥsignalRegressor p q Y U t=0 := by
  rw [physical_regressor_filter_pairing]
  simp only [Pi.add_apply,Pi.neg_apply,zero_prehistory_polynomial_filter _ Y hY t ht,
    zero_prehistory_polynomial_filter _ U hU t ht,neg_zero,zero_add]

theorem actual_reference_strong_response (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (W : Matrix (Fin m) (Fin m) ℝ) (cinv : ℕ → ℝ)
    (hinv : (Bc:PowerSeries ℝ)*PowerSeries.mk cinv=1)
    (cP : Fin m → ℕ → ℝ)
    (hcP : ∀ i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=
      (sourceWhitenedTransferNumerator p q m D S W i:PowerSeries ℝ))
    (R U : ℤ → ℝ) (hR : ∀ t : ℤ,t<0 → R t=0) (hU : ∀ t : ℤ,t<0 → U t=0)
    (hplant : polynomialFilter (1+D*Ac) R=polynomialFilter (D*Bc) U) :
    let Γ:=LinearMap.toMatrix' ((fullCoordinateMap p q m k Ac Bc S).comp
      (Matrix.toLin' (strongWhiteningBlock m (k+1) W)))
    ∀ t : ℤ,∀ i : Fin m,(Γᵀ*ᵥsignalRegressor p q R U t) (Sum.inl i)=
      preservedResponse 0 (polynomialFilter Bc U-polynomialFilter Ac R) (cP i) t := by
  dsimp only
  intro t i
  rw [actual_gamma_strong_row]
  have hqpre : ∀ j : ℤ,j<0 → (polynomialFilter Bc U-polynomialFilter Ac R) j=0 := by
    intro j hj
    simp only [Pi.sub_apply,zero_prehistory_polynomial_filter Bc U hU j hj,
      zero_prehistory_polynomial_filter Ac R hR j hj,sub_self]
  have hres : plantHistoryResidual D Ac Bc R U 0=0 := by
    dsimp only [plantHistoryResidual]
    rw [hplant]
    simp only [sub_self,sub_zero]
  have hstrong:=canonical_strong_filter_with_history p q m k D Ac Bc hAc hA hB hsize S hS R U 0
    (Wᵀ*ᵥPi.single i (1:ℝ))
  simp only [hres,map_zero,sub_zero] at hstrong
  have hlow : (fun j : ℤ=>if 0≤j then (polynomialFilter Bc U-polynomialFilter Ac R) j else 0)=
      polynomialFilter Bc U-polynomialFilter Ac R := by
    funext j
    by_cases hj : 0≤j
    · rw [if_pos hj]
    · rw [if_neg hj,hqpre j (by omega)]
  have he := causal_polynomial_solution_unique Bc cinv hinv
    (fun j=>signedParameterEquiv p q (S (Wᵀ*ᵥPi.single i (1:ℝ))) ⬝ᵥsignalRegressor p q R U j)
    (preservedResponse 0 (polynomialFilter Bc U-polynomialFilter Ac R) (cP i))
    (physical_projection_zero_prehistory p q _ R U hR hU)
    (fun j hj=>preserved_response_before_start 0 _ (cP i) j hj) (fun n=>by
      rw [congrFun hstrong (n:ℤ),preserved_response_denominator _ Bc _ (cP i) 0 (hcP i),hlow]
      rfl)
  exact congrFun he t

end GramCov.RecordMeasure
