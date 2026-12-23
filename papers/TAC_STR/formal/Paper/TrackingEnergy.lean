import Paper.HistorySeminorm

set_option autoImplicit false
open Real Matrix Paper002 Paper002.Moment GramCov.GrowthState
open scoped BigOperators
namespace GramCov.FrozenTracking

theorem tracking_energy_of_contraction (p q : ℕ) (truth : Vec (p+(q+1)))
    (S : Seminorm ℝ (FiniteHistory p q)) (θ : ℕ → Vec (p+(q+1)))
    (h₀ : FiniteHistory p q) (r w : ℕ → ℝ) (ρ : ℝ) (hρ : 0<ρ) (hρ1 : ρ<1) (T : ℕ)
    (hcon : ∀ j<T-1,∀h : FiniteHistory p q,S (finiteHistoryStep p q truth (θ j) h 0 0)≤ρ*S h) :
    (∑ j ∈ Finset.range T,(S (trackingError p q truth θ h₀ r w j))^2)≤
      (S h₀)^2/(1-ρ)+(∑ j ∈ Finset.range (T-1),(S (frozenChange p q truth θ r w j))^2)/(1-ρ)^2 := by
  have he : ∀j<T-1,(S (trackingError p q truth θ h₀ r w (j+1)))^2≤
      ρ*(S (trackingError p q truth θ h₀ r w j))^2+
      (1-ρ)⁻¹*(S (frozenChange p q truth θ r w j))^2 := by
    intro j hj
    have hs : S (trackingError p q truth θ h₀ r w (j+1))≤
        ρ*S (trackingError p q truth θ h₀ r w j)+S (frozenChange p q truth θ r w j) := by
      rw [tracking_error_step]
      exact (map_add_le_add S _ _).trans (add_le_add_right (hcon j hj _) _)
    simpa only [one_pow,one_div] using scalar_contraction_square ρ 1
      (S (trackingError p q truth θ h₀ r w j)) (S (trackingError p q truth θ h₀ r w (j+1)))
      (S (frozenChange p q truth θ r w j)) hρ hρ1 zero_lt_one
      (apply_nonneg S _) (apply_nonneg S _) (apply_nonneg S _) (by simpa only [one_mul] using hs)
  simpa only [tracking_error_initial] using scalar_tracking_total
    (fun j=>(S (trackingError p q truth θ h₀ r w j))^2)
    (fun j=>(S (frozenChange p q truth θ r w j))^2) ρ hρ hρ1
    (fun j=>sq_nonneg _) (fun j=>sq_nonneg _) T he

theorem regressor_tracking_point_bound (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (M : ℝ) (hM : 1≤M) (hM0 : 0≤M) (ρ : ℝ) (hρ : 0≤ρ)
    (θ : Vec (p+(q+1)))
    (hcon : ∀h : FiniteHistory p q,historySeminorm p q truth hB M hM0 (finiteHistoryStep p q truth θ h 0 0)≤
      ρ*historySeminorm p q truth hB M hM0 h) (h f : FiniteHistory p q) (r : ℝ) :
    coordinateSquare (finitePhi p q θ h r-finitePhi p q θ f r)≤
      (((2:ℝ)^p)^2*(1+ρ^2))*(historySeminorm p q truth hB M hM0 (h-f))^2 := by
  rw [finite_phi_difference]
  have hh:=finite_phi_energy_bound p q truth θ hB M hM hM0 (h-f) 0 0
  have hc:=pow_le_pow_left₀ (apply_nonneg (historySeminorm p q truth hB M hM0) _ ) (hcon (h-f)) 2
  have hm:=mul_le_mul_of_nonneg_left hc (sq_nonneg ((2:ℝ)^p))
  nlinarith only [hh,hm]

end GramCov.FrozenTracking
