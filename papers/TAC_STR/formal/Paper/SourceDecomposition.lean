import Paper.SourcePhysicalRecord
set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix GramCov.SourceWeak Paper002.Moment
open scoped BigOperators

theorem source_actual_strong_decomposition (p q r k : ℕ) (D Ac Bc B : ℝ[X])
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
      ∃ ξ : ℕ → Fin (r+1) → ℝ,∃ C : ℝ,0≤C ∧
        (∀ n : ℕ,∀ i : Fin (r+1),(Γᵀ*ᵥsignalRegressor p q Y U (n:ℤ)) (Sum.inl i)=
          linearNoiseRun F c (fun j (_ : Unit)=>w (j:ℤ)) n () i+
          preservedResponse (-(k:ℤ)) (polynomialFilter Bc U-polynomialFilter Ac Y) (cP i) (n:ℤ)+ξ n i) ∧
        ∀ n : ℕ,‖WithLp.toLp 2 (ξ n)‖≤C*ρ^n := by
  dsimp only
  have hBc:= (factored_minimum_phase B D Bc hFB hmin).2
  obtain ⟨cinv,h0,hs,⟨ρ,K,hρ,hρ1,hK,hgeom⟩,hinv⟩:=minimum_phase_causal_inverse Bc hBc
  have hdegree : Bc.natDegree<r+1 := by omega
  have hB0 : Bc.coeff 0≠0 := by
    intro hz
    apply hBc 0 (by simp)
    rw [←Polynomial.coeff_zero_eq_aeval_zero',hz,map_zero]
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro Y U w hplant
  have heach (i : Fin (r+1)) : ∃ E : ℝ[X],∀ n : ℕ,
      signedParameterEquiv p q (S (Wᵀ*ᵥPi.single i (1:ℝ))) ⬝ᵥsignalRegressor p q Y U (n:ℤ)=
        -PowerSeries.coeff n (PowerSeries.mk cinv*
          (((X*Polynomial.ofFn (r+1) (Wᵀ*ᵥPi.single i (1:ℝ)):ℝ[X]):PowerSeries ℝ)*
            PowerSeries.mk (fun j : ℕ=>w (j:ℤ))))+
        preservedResponse (-(k:ℤ)) (polynomialFilter Bc U-polynomialFilter Ac Y) (cP i) (n:ℤ)+
          PowerSeries.coeff n (PowerSeries.mk cinv*(E:PowerSeries ℝ)) := by
    apply actual_rational_record_decomposition Bc (sourceWhitenedTransferNumerator p q (r+1) D S W i)
      (X*Polynomial.ofFn (r+1) (Wᵀ*ᵥPi.single i (1:ℝ))) cinv (cP i) hinv (hcP i) (-(k:ℤ)) (by omega)
      (fun n=>signedParameterEquiv p q (S (Wᵀ*ᵥPi.single i (1:ℝ))) ⬝ᵥsignalRegressor p q Y U n)
      (polynomialFilter Bc U-polynomialFilter Ac Y) w (plantHistoryResidual D Ac Bc Y U w)
    · intro n
      exact history_residual_zero_at D Ac Bc Y U w (n:ℤ) (hplant n)
    · intro n
      exact congrFun (canonical_strong_filter_with_history p q (r+1) k D Ac Bc hAc hA hB hsize S hS Y U w
        (Wᵀ*ᵥPi.single i (1:ℝ))) (n:ℤ)
  choose E hE using heach
  let ξ : ℕ → Fin (r+1) → ℝ:=fun n i=>PowerSeries.coeff n (PowerSeries.mk cinv*(E i:PowerSeries ℝ))
  let Ci : Fin (r+1) → ℝ:=fun i=>K*(∑ j∈Finset.range ((E i).natDegree+1),|(E i).coeff j| * (ρ^j)⁻¹)
  have hCi (i : Fin (r+1)) : 0≤Ci i :=
    mul_nonneg hK.le (Finset.sum_nonneg (fun j _=>mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (pow_nonneg hρ.le _))))
  have hξ (i : Fin (r+1)) (n : ℕ) : |ξ n i|≤Ci i*ρ^n := by
    dsimp only [ξ,Ci]
    rw [mul_comm (PowerSeries.mk cinv) (E i:PowerSeries ℝ)]
    exact finite_forcing_geometric cinv (E i) ρ K hρ hK.le hgeom n
  refine ⟨ξ,∑ i,Ci i,Finset.sum_nonneg (fun i _=>hCi i),?_,?_⟩
  · intro n i
    rw [actual_gamma_strong_row,hE i n,
      actual_whitened_noise_state_row Bc hdegree hB0 W hW cinv hinv]
  · intro n
    calc
      ‖WithLp.toLp 2 (ξ n)‖≤coordinateAbs (ξ n):=euclidean_norm_le_coordinate_abs _
      _ ≤ ∑ i : Fin (r+1),Ci i*ρ^n:=Finset.sum_le_sum (fun i _=>hξ i n)
      _ = (∑ i : Fin (r+1),Ci i)*ρ^n:=(Finset.sum_mul _ _ _).symm

end GramCov.RecordMeasure
