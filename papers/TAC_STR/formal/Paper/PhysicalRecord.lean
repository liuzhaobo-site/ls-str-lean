import Paper.RecordReference
import Paper.SourceRational

set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix GramCov.SourceWeak
open scoped BigOperators

theorem causal_inverse_product_identity (B P : ℝ[X]) (cinv cP : ℕ → ℝ)
    (hinv : (B:PowerSeries ℝ)*PowerSeries.mk cinv=1)
    (hP : (B:PowerSeries ℝ)*PowerSeries.mk cP=(P:PowerSeries ℝ)) :
    PowerSeries.mk cP=PowerSeries.mk cinv*(P:PowerSeries ℝ) := by
  rw [←hP,←mul_assoc,mul_comm (PowerSeries.mk cinv) (B:PowerSeries ℝ),hinv,one_mul]

theorem actual_rational_record_decomposition (B P N : ℝ[X]) (cinv cP : ℕ → ℝ)
    (hinv : (B:PowerSeries ℝ)*PowerSeries.mk cinv=1)
    (hP : (B:PowerSeries ℝ)*PowerSeries.mk cP=(P:PowerSeries ℝ))
    (a : ℤ) (ha : a≤0) (f q w r : ℤ → ℝ)
    (hr : ∀ n : ℕ,r (n:ℤ)=0)
    (heq : ∀ n : ℕ,polynomialFilter B f (n:ℤ)=
      polynomialFilter P q (n:ℤ)-polynomialFilter N w (n:ℤ)-polynomialFilter N r (n:ℤ)) :
    ∃ E : ℝ[X],∀ n : ℕ,f (n:ℤ)=
      -PowerSeries.coeff n (PowerSeries.mk cinv*((N:PowerSeries ℝ)*PowerSeries.mk (fun j : ℕ=>w (j:ℤ))))+
      preservedResponse a q cP (n:ℤ)+PowerSeries.coeff n (PowerSeries.mk cinv*(E:PowerSeries ℝ)) := by
  obtain ⟨Ex,hx⟩:=rational_transfer_with_history B P N cinv f q w r hinv hr heq
  let qlow : ℤ → ℝ:=fun t=>if a≤t then q t else 0
  obtain ⟨Ey,hy⟩:=rational_transfer_with_history B P 0 cinv (preservedResponse a q cP) qlow 0 0 hinv
    (fun _=>rfl) (fun n=>by
      rw [preserved_response_denominator P B q cP a hP]
      simp only [map_zero,LinearMap.zero_apply,Pi.zero_apply,sub_zero]
      rfl)
  have hq : PowerSeries.mk (fun n : ℕ=>qlow (n:ℤ))=PowerSeries.mk (fun n : ℕ=>q (n:ℤ)) := by
    ext n
    simp only [PowerSeries.coeff_mk,qlow,if_pos (ha.trans (Int.natCast_nonneg n))]
  rw [hq] at hy
  simp only [Polynomial.coe_zero,map_zero,zero_mul,sub_zero] at hy
  refine ⟨Ex-Ey,?_⟩
  intro n
  have hx' := congrArg (PowerSeries.coeff n) hx
  have hy' := congrArg (PowerSeries.coeff n) hy
  simp only [PowerSeries.coeff_mk,Polynomial.coe_sub,map_add,map_sub,mul_add,mul_sub] at hx' hy' ⊢
  linarith

theorem minimum_phase_record_decomposition (B P N : ℝ[X])
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0) :
    ∃ cinv cP : ℕ → ℝ,∃ ρ : ℝ,0<ρ ∧ ρ<1 ∧
      Summable (fun n : ℕ=>|cP n|) ∧
      (B:PowerSeries ℝ)*PowerSeries.mk cinv=1 ∧
      (B:PowerSeries ℝ)*PowerSeries.mk cP=(P:PowerSeries ℝ) ∧
      ∀ (a : ℤ),a≤0 → ∀ (f q w r : ℤ → ℝ),
      (∀ n : ℕ,r (n:ℤ)=0) →
      (∀ n : ℕ,polynomialFilter B f (n:ℤ)=
        polynomialFilter P q (n:ℤ)-polynomialFilter N w (n:ℤ)-polynomialFilter N r (n:ℤ)) →
      ∃ E : ℝ[X],∃ C : ℝ,0≤C ∧
        (∀ n : ℕ,f (n:ℤ)=
          -PowerSeries.coeff n (PowerSeries.mk cinv*((N:PowerSeries ℝ)*PowerSeries.mk (fun j : ℕ=>w (j:ℤ))))+
          preservedResponse a q cP (n:ℤ)+PowerSeries.coeff n (PowerSeries.mk cinv*(E:PowerSeries ℝ))) ∧
        ∀ n : ℕ,|PowerSeries.coeff n (PowerSeries.mk cinv*(E:PowerSeries ℝ))|≤C*ρ^n := by
  obtain ⟨cinv,h0,hs,⟨ρ,K,hρ,hρ1,hK,hgeom⟩,hinv⟩:=minimum_phase_causal_inverse B hmin
  obtain ⟨cP,hcs,hcgeom,hcseries⟩:=minimum_phase_rational_real_kernel P B hmin
  have hP:=rational_kernel_formal_series P B cP hcs hmin hcseries
  refine ⟨cinv,cP,ρ,hρ,hρ1,hcs,hinv,hP,?_⟩
  intro a ha f q w r hr heq
  obtain ⟨E,hE⟩:=actual_rational_record_decomposition B P N cinv cP hinv hP a ha f q w r hr heq
  let C:=K*(∑ j∈Finset.range (E.natDegree+1),|E.coeff j| *(ρ^j)⁻¹)
  refine ⟨E,C,?_,hE,?_⟩
  · exact mul_nonneg hK.le (Finset.sum_nonneg (fun j _=>mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (pow_nonneg hρ.le _))))
  · intro n
    rw [mul_comm (PowerSeries.mk cinv) (E:PowerSeries ℝ)]
    exact finite_forcing_geometric cinv E ρ K hρ hK.le hgeom n

theorem source_strong_record_decomposition (p q m k : ℕ) (D Ac Bc B : ℝ[X])
    (hFB : B=D*Bc) (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (β : Fin m → ℝ) :
    let P : ℝ[X]:=Polynomial.ofFn q (S β).2-D*(X*Polynomial.ofFn m β)
    ∃ cinv cP : ℕ → ℝ,∃ ρ : ℝ,0<ρ ∧ ρ<1 ∧
      Summable (fun n : ℕ=>|cP n|) ∧
      (Bc:PowerSeries ℝ)*PowerSeries.mk cinv=1 ∧
      (Bc:PowerSeries ℝ)*PowerSeries.mk cP=(P:PowerSeries ℝ) ∧
      ∀ (Y U w : ℤ → ℝ),
      (∀ n : ℕ,polynomialFilter (1+D*Ac) Y (n:ℤ)=
        polynomialFilter (D*Bc) U (n:ℤ)+w (n:ℤ)) →
      ∃ E : ℝ[X],∃ C : ℝ,0≤C ∧
        (∀ n : ℕ,signedParameterEquiv p q (S β) ⬝ᵥsignalRegressor p q Y U (n:ℤ)=
          -PowerSeries.coeff n (PowerSeries.mk cinv*
            (((X*Polynomial.ofFn m β:ℝ[X]):PowerSeries ℝ)*PowerSeries.mk (fun j : ℕ=>w (j:ℤ))))+
          preservedResponse (-(k:ℤ)) (polynomialFilter Bc U-polynomialFilter Ac Y) cP (n:ℤ)+
            PowerSeries.coeff n (PowerSeries.mk cinv*(E:PowerSeries ℝ))) ∧
        ∀ n : ℕ,|PowerSeries.coeff n (PowerSeries.mk cinv*(E:PowerSeries ℝ))|≤C*ρ^n := by
  dsimp only
  obtain ⟨cinv,cP,ρ,hρ,hρ1,hcs,hinv,hP,h⟩:=minimum_phase_record_decomposition Bc
    (Polynomial.ofFn q (S β).2-D*(X*Polynomial.ofFn m β)) (X*Polynomial.ofFn m β)
    (factored_minimum_phase B D Bc hFB hmin).2
  refine ⟨cinv,cP,ρ,hρ,hρ1,hcs,hinv,hP,?_⟩
  intro Y U w hplant
  apply h (-(k:ℤ)) (by omega)
    (fun n=>signedParameterEquiv p q (S β) ⬝ᵥsignalRegressor p q Y U n)
    (polynomialFilter Bc U-polynomialFilter Ac Y) w (plantHistoryResidual D Ac Bc Y U w)
  · intro n
    exact history_residual_zero_at D Ac Bc Y U w (n:ℤ) (hplant n)
  · intro n
    exact congrFun (canonical_strong_filter_with_history p q m k D Ac Bc hAc hA hB hsize S hS Y U w β) (n:ℤ)

end GramCov.RecordMeasure
