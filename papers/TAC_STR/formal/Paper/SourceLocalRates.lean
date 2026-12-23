import Paper.SourcePerformanceReduction

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace GramCov.Nonexit
open Paper002 Paper002.Moment GramCov.GrowthState Real Matrix Filter Asymptotics MeasureTheory
open scoped BigOperators Topology ProbabilityTheory

-- latex/main.tex:572,898-915. This is the rate consequence of the already proved
-- unweighted B.1 bound on paths where the stopping conditions never fail.
theorem local_log_budget_sublinear (H D : ℝ) (hH : 0<H) :
    (fun N : ℕ=>D+Real.log (1+(N:ℝ)/H)) =o[atTop] (fun N=>(N:ℝ)) := by
  have ht : Tendsto (fun N : ℕ=>1+(N:ℝ)/H) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_natCast_atTop_atTop :
      Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop).atTop_div_const hH)
  have hb : (fun N : ℕ=>1+(N:ℝ)/H) =O[atTop] (fun N=>(N:ℝ)) := by
    apply IsBigO.of_bound (1+1/H)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : (1:ℝ)≤N:=by exact_mod_cast hN
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (Nat.cast_nonneg N)]
    have hh : 0≤(N:ℝ)/H:=div_nonneg (Nat.cast_nonneg N) hH.le
    have he : (1+1/H)*(N:ℝ)=(N:ℝ)+(N:ℝ)/H:=by ring
    rw [he]
    linarith
  have hl := (Real.isLittleO_log_id_atTop.comp_tendsto ht).trans_isBigO hb
  have hd := (Asymptotics.isLittleO_const_id_atTop D).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop)
  exact hd.add hl

theorem source_local_energy_residual_rate (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (C D H : ℝ)
    (hC : 0≤C) (hD : 0≤D) (hH : 0<H)
    (hbudget : ∀ N : ℕ,(∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2)≤
      C*(D+Real.log (1+(N:ℝ)/H))) :
    (fun N=>∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2)
      =o[atTop] (fun N=>(N:ℝ)) := by
  have hb : (fun N=>∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2)
      =O[atTop] (fun N : ℕ=>D+Real.log (1+(N:ℝ)/H)) := by
    apply IsBigO.of_bound C
    filter_upwards with N
    have hn : 0≤∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2:=
      Finset.sum_nonneg (fun j _=>sq_nonneg _)
    have hl : 0≤Real.log (1+(N:ℝ)/H):=Real.log_nonneg
      (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg N) hH.le))
    rw [Real.norm_of_nonneg hn,Real.norm_of_nonneg (add_nonneg hD hl)]
    exact hbudget N
  exact hb.trans_isLittleO (local_log_budget_sublinear H D hH)

theorem source_local_energy_performance (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (C D H Y v : ℝ)
    (hC : 0≤C) (hD : 0≤D) (hH : 0<H) (hr : ∀j,|r j|≤Y)
    (hbudget : ∀N : ℕ,(∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2)≤
      C*(D+Real.log (1+(N:ℝ)/H)))
    (hW : Tendsto (fun N=>(∑j∈Finset.range N,(w j)^2)/(N:ℝ)) atTop (𝓝 v)) :
    (fun N=>∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2)
      =o[atTop] (fun N=>(N:ℝ)) ∧
    Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s₀ r w)
      =O[atTop] (fun N=>(N:ℝ)) ∧
    (let a:=fun N=>(∑j∈Finset.range N,
      (((Paper002.closedRun p q truth s₀ r w j).2.1 0)^2+
        (Paper002.closedInput p q (Paper002.closedRun p q truth s₀ r w j) (r j))^2))/(N:ℝ)
     ∃K : ℝ,0<K ∧ IsBoundedUnder (·≤·) atTop a ∧ limsup a atTop≤K) ∧
    Tendsto (fun N=>(∑j∈Finset.range N,
      ((Paper002.closedRun p q truth s₀ r w (j+1)).2.1 0-r j)^2)/(N:ℝ)) atTop (𝓝 v) := by
  have hR:=source_local_energy_residual_rate p q truth s₀ r w C D H hC hD hH hbudget
  refine ⟨hR,GramCov.source_residual_rate_regressor_bigO p q truth hB s₀ r w Y v hr hR hW,
    GramCov.source_residual_rate_stability p q truth hB s₀ r w Y v hr hR hW,?_⟩
  have ht:=GramCov.tracking_mean_of_residual_energy
    (fun j=>Paper002.closedResidual p q truth s₀ r w j) w v hR hW
  have he (j : ℕ) : (Paper002.closedRun p q truth s₀ r w (j+1)).2.1 0-r j=
      Paper002.closedResidual p q truth s₀ r w j+w j:=by
    rw [Paper002.closed_output_equation,Paper002.closedResidual]
    ring
  simpa only [he] using ht

end GramCov.Nonexit
