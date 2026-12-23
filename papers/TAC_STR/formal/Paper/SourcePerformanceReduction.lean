import Paper.EnergyControl
import Paper.TrackingMean
import LegacyPaper002.EndpointRates
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace GramCov
open Paper002 Paper002.Moment GrowthState Real Matrix Filter Asymptotics MeasureTheory
open scoped BigOperators Topology ProbabilityTheory

-- Source main.tex:244-251. No coefficient closeness or bounded regressor premise is used.
theorem source_residual_rate_linear_information (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s₀ : Paper002.ClosedState p q) (r w : ℕ → ℝ) (Y v : ℝ) (hr : ∀ j,|r j|≤Y)
    (hR : (fun N=>∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2)
      =o[atTop] (fun N=>(N:ℝ)))
    (hW : Tendsto (fun N=>(∑j∈Finset.range N,(w j)^2)/(N:ℝ)) atTop (𝓝 v)) :
    ∃ C : ℝ,0<C ∧ ∀ N,Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s₀ r w) N≤C*(1+(N:ℝ)) := by
  have hRlim : Tendsto (fun N=>(∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2)/(N:ℝ))
      atTop (𝓝 0) := by
    apply (isLittleO_iff_tendsto (fun N hN=>?_)).mp hR
    have hn : N=0:=by exact_mod_cast hN
    simp [hn]
  obtain ⟨Jr,hJr,hRb⟩:=Paper002.Moment.EndpointRates.noise_sum_linear_bound
    (Paper002.closedResidual p q truth s₀ r w) 0 hRlim
  obtain ⟨Jw,hJw,hWb⟩:=Paper002.Moment.EndpointRates.noise_sum_linear_bound w v hW
  obtain ⟨K,hK,hbalance⟩:=closed_regressor_energy_control p q truth hB s₀ r w Y hr
  refine ⟨K*(1+Jr+Jw),by positivity,?_⟩
  intro N
  have hsum:=add_le_add (hRb N) (hWb N)
  have hmul:=mul_le_mul_of_nonneg_left hsum hK.le
  have hb:=hbalance N
  nlinarith only [hb,hmul]

theorem source_residual_rate_regressor_bigO (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s₀ : Paper002.ClosedState p q) (r w : ℕ → ℝ) (Y v : ℝ) (hr : ∀ j,|r j|≤Y)
    (hR : (fun N=>∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2)
      =o[atTop] (fun N=>(N:ℝ)))
    (hW : Tendsto (fun N=>(∑j∈Finset.range N,(w j)^2)/(N:ℝ)) atTop (𝓝 v)) :
    Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s₀ r w)
      =O[atTop] (fun N=>(N:ℝ)) := by
  obtain ⟨C,hC,hb⟩:=source_residual_rate_linear_information p q truth hB s₀ r w Y v hr hR hW
  apply IsBigO.of_bound (2*C)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (1:ℝ)≤N:=by exact_mod_cast hN
  have h0 : 0≤Paper002.regressorEnergy (Paper002.closedTrajectory p q truth s₀ r w) N:=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _)
  rw [Real.norm_of_nonneg h0,Real.norm_of_nonneg (Nat.cast_nonneg N)]
  have hh:=hb N
  nlinarith [mul_nonneg hC.le (by linarith : 0≤(N:ℝ)-1)]

theorem source_residual_rate_output_input_bound (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s₀ : Paper002.ClosedState p q) (r w : ℕ → ℝ) (Y v : ℝ) (hr : ∀ j,|r j|≤Y)
    (hR : (fun N=>∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2)
      =o[atTop] (fun N=>(N:ℝ)))
    (hW : Tendsto (fun N=>(∑j∈Finset.range N,(w j)^2)/(N:ℝ)) atTop (𝓝 v)) :
    ∃ C : ℝ,0<C ∧ ∀ N,
      (∑j∈Finset.range N,(((Paper002.closedRun p q truth s₀ r w j).2.1 0)^2+
        (Paper002.closedInput p q (Paper002.closedRun p q truth s₀ r w j) (r j))^2))≤C*(1+(N:ℝ)) := by
  have hRlim : Tendsto (fun N=>(∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2)/(N:ℝ))
      atTop (𝓝 0) := by
    apply (isLittleO_iff_tendsto (fun N hN=>?_)).mp hR
    have hn : N=0:=by exact_mod_cast hN
    simp [hn]
  obtain ⟨Jr,hJr,hRb⟩:=Paper002.Moment.EndpointRates.noise_sum_linear_bound
    (Paper002.closedResidual p q truth s₀ r w) 0 hRlim
  obtain ⟨Jw,hJw,hWb⟩:=Paper002.Moment.EndpointRates.noise_sum_linear_bound w v hW
  obtain ⟨K,hK,hreg⟩:=source_residual_rate_linear_information p q truth hB s₀ r w Y v hr hR hW
  let C:=3*(Jr+Y^2+Jw)+K+(s₀.2.1 0)^2
  have hC : 0<C:=by dsimp only [C];positivity
  refine ⟨C,hC,?_⟩
  intro N
  let run:=Paper002.closedRun p q truth s₀ r w
  let e:=Paper002.closedResidual p q truth s₀ r w
  have hin (j : ℕ) : (Paper002.closedInput p q (run j) (r j))^2≤
      Paper002.coordinateSquare (Paper002.closedTrajectory p q truth s₀ r w j):=by
    have hh:=regressor_physical_input_square p q (run j) (r j)
    have h0 : 0≤Paper002.coordinateSquare (physicalHistory p q (run j)):=
      Finset.sum_nonneg fun _ _=>sq_nonneg _
    change _≤Paper002.coordinateSquare (Paper002.closedPhi p q (run j) (r j))
    linarith only [hh,h0]
  have hins:=Finset.sum_le_sum (fun j (_ : j∈Finset.range N)=>hin j)
  have href : (∑j∈Finset.range N,(r j)^2)≤Y^2*(N:ℝ):=by
    calc
      _≤∑_j∈Finset.range N,Y^2:=Finset.sum_le_sum (fun j _=>by
        have hh:=mul_self_le_mul_self (abs_nonneg (r j)) (hr j)
        simpa only [←pow_two,sq_abs] using hh)
      _=_:=by simp [mul_comm]
  have hy (j : ℕ) : ((run (j+1)).2.1 0)^2≤3*((e j)^2+(r j)^2+(w j)^2):=by
    have he : (run (j+1)).2.1 0=e j+r j+w j:=by
      rw [Paper002.closed_output_equation]
      dsimp only [e,Paper002.closedResidual]
      ring
    rw [he]
    nlinarith only [sq_nonneg (e j-r j),sq_nonneg (e j-w j),sq_nonneg (r j-w j)]
  have hys:=Finset.sum_le_sum (fun j (_ : j∈Finset.range N)=>hy j)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib] at hys
  have hshift:=shifted_energy_sum (fun j=>((run j).2.1 0)^2) N
  have hRn:=hRb N
  have hWn:=hWb N
  have hregn:=hreg N
  change 1+(∑j∈Finset.range N,Paper002.coordinateSquare
    (Paper002.closedTrajectory p q truth s₀ r w j))≤K*(1+(N:ℝ)) at hregn
  have hinit : (s₀.2.1 0)^2≤(s₀.2.1 0)^2*(1+(N:ℝ)):=by
    nlinarith only [mul_nonneg (sq_nonneg (s₀.2.1 0)) (Nat.cast_nonneg (α:=ℝ) N)]
  rw [Finset.sum_add_distrib]
  change (∑j∈Finset.range N,((run j).2.1 0)^2)+
    (∑j∈Finset.range N,(Paper002.closedInput p q (run j) (r j))^2)≤_
  change (∑j∈Finset.range N,(e j)^2)≤_ at hRn
  change (∑j∈Finset.range N,((run (j+1)).2.1 0)^2)=
    (∑j∈Finset.range N,((run j).2.1 0)^2)+((run N).2.1 0)^2-(s₀.2.1 0)^2 at hshift
  dsimp only [C]
  nlinarith only [hys,hshift,hRn,hWn,hregn,hins,href,hinit,sq_nonneg ((run N).2.1 0)]

theorem source_residual_rate_stability (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s₀ : Paper002.ClosedState p q) (r w : ℕ → ℝ) (Y v : ℝ) (hr : ∀ j,|r j|≤Y)
    (hR : (fun N=>∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2)
      =o[atTop] (fun N=>(N:ℝ)))
    (hW : Tendsto (fun N=>(∑j∈Finset.range N,(w j)^2)/(N:ℝ)) atTop (𝓝 v)) :
    let a:=fun N=>(∑j∈Finset.range N,(((Paper002.closedRun p q truth s₀ r w j).2.1 0)^2+
        (Paper002.closedInput p q (Paper002.closedRun p q truth s₀ r w j) (r j))^2))/(N:ℝ)
    ∃ C : ℝ,0<C ∧ IsBoundedUnder (·≤·) atTop a ∧ limsup a atTop≤C := by
  dsimp only
  obtain ⟨C,hC,hb⟩:=source_residual_rate_output_input_bound p q truth hB s₀ r w Y v hr hR hW
  let a:=fun N=>(∑j∈Finset.range N,(((Paper002.closedRun p q truth s₀ r w j).2.1 0)^2+
        (Paper002.closedInput p q (Paper002.closedRun p q truth s₀ r w j) (r j))^2))/(N:ℝ)
  have ha (N : ℕ) : 0≤a N:=div_nonneg (Finset.sum_nonneg fun _ _=>by positivity) (Nat.cast_nonneg N)
  have hlo : IsBoundedUnder (·≥·) atTop a:=isBoundedUnder_of ⟨0,ha⟩
  have hup : ∀ᶠ N in atTop,a N≤2*C:=by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : (1:ℝ)≤N:=by exact_mod_cast hN
    have hn0 : (0:ℝ)<N:=by linarith
    dsimp only [a]
    apply (div_le_iff₀ hn0).mpr
    have hh:=hb N
    nlinarith [mul_nonneg hC.le (by linarith : 0≤(N:ℝ)-1)]
  exact ⟨2*C,by positivity,isBoundedUnder_of_eventually_le hup,
    limsup_le_of_le hlo.isCoboundedUnder_le hup⟩

theorem source_performance_reduction {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s₀ : Ω→Paper002.ClosedState p q) (r w : ℕ→Ω→ℝ) (v : ℝ)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hR : ∀ᵐω∂μ,(fun N=>∑j∈Finset.range N,
      (Paper002.closedResidual p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j)^2)
      =o[atTop] (fun N=>(N:ℝ)))
    (hW : ∀ᵐω∂μ,Tendsto (fun N=>(∑j∈Finset.range N,(w j ω)^2)/(N:ℝ)) atTop (𝓝 v)) :
    ∀ᵐω∂μ,
      (Paper002.regressorEnergy (Paper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω))
        =O[atTop] (fun N=>(N:ℝ))) ∧
      (let a:=fun N=>(∑j∈Finset.range N,
        (((Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j).2.1 0)^2+
        (Paper002.closedInput p q (Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j) (r j ω))^2))/(N:ℝ)
       ∃C : ℝ,0<C ∧ IsBoundedUnder (·≤·) atTop a ∧ limsup a atTop≤C) ∧
      Tendsto (fun N=>(∑j∈Finset.range N,
        ((Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) (j+1)).2.1 0-r j ω)^2)/(N:ℝ))
        atTop (𝓝 v) := by
  filter_upwards [href,hR,hW] with ω hr hRω hWω
  obtain ⟨Y,hY⟩:=hr
  refine ⟨source_residual_rate_regressor_bigO p q truth hB (s₀ ω) _ _ Y v hY hRω hWω,
    source_residual_rate_stability p q truth hB (s₀ ω) _ _ Y v hY hRω hWω,?_⟩
  have ht:=tracking_mean_of_residual_energy
    (fun j=>Paper002.closedResidual p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j)
    (fun j=>w j ω) v hRω hWω
  have he (j : ℕ) :
      (Paper002.closedRun p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) (j+1)).2.1 0-r j ω=
      Paper002.closedResidual p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j+w j ω:=by
    rw [Paper002.closed_output_equation,Paper002.closedResidual]
    ring
  simpa only [he] using ht

end GramCov
