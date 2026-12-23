import Paper.CommonStability
import Paper.SourcePerformanceReduction
import LegacyPaper002.GuoBursts
import LegacyPaper002.GuoGlobal
import LegacyPaper002.EndpointRates

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace GramCov.Nonexit
open Real Matrix Filter Asymptotics Paper002 Paper002.Moment GramCov.GrowthState
  GramCov.LocalEnergy Paper002.Moment.GuoBursts
open scoped BigOperators Topology

theorem contractive_energy_power (E f : ℕ→ℝ) (ρ C K γ : ℝ)
    (hρ : 0≤ρ) (hρ1 : ρ<1) (hC : 0≤C) (hK : 0≤K) (hγ : 0≤γ)
    (hE : 0≤E 0) (hstep : ∀n,E (n+1)≤ρ*E n+C*f n)
    (hf : ∀n,f n≤K*(1+(n:ℝ))^γ) :
    ∀n,E n≤(E 0+C*K/(1-ρ))*(1+(n:ℝ))^γ := by
  let A:=E 0+C*K/(1-ρ)
  have hd : 0<1-ρ:=sub_pos.mpr hρ1
  have hA : 0≤A:=add_nonneg hE (div_nonneg (mul_nonneg hC hK) hd.le)
  have hcoef : ρ*A+C*K≤A:=by
    dsimp only [A]
    have he : (1-ρ)*(C*K/(1-ρ))=C*K:=mul_div_cancel₀ _ hd.ne'
    nlinarith only [he,mul_nonneg hd.le hE]
  intro n
  induction n with
  | zero=>simpa only [Nat.cast_zero,add_zero,Real.one_rpow,mul_one] using le_add_of_nonneg_right (div_nonneg (mul_nonneg hC hK) hd.le)
  | succ n ih=>
    have hp : (1+(n:ℝ))^γ≤(1+((n+1:ℕ):ℝ))^γ:=
      Real.rpow_le_rpow (by positivity) (by rw [Nat.cast_add,Nat.cast_one];linarith) hγ
    calc
      E (n+1)≤ρ*E n+C*f n:=hstep n
      _≤ρ*(A*(1+(n:ℝ))^γ)+C*(K*(1+(n:ℝ))^γ):=
        add_le_add (mul_le_mul_of_nonneg_left ih hρ) (mul_le_mul_of_nonneg_left (hf n) hC)
      _=(ρ*A+C*K)*(1+(n:ℝ))^γ:=by ring
      _≤A*(1+(n:ℝ))^γ:=mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (by positivity) _)
      _≤A*(1+((n+1:ℕ):ℝ))^γ:=mul_le_mul_of_nonneg_left hp hA

theorem source_parameter_ball_regressor_power (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0) :
    ∃δ : ℝ,0<δ ∧ ∀(s₀ : Paper002.ClosedState p q)(r w : ℕ→ℝ)(K γ : ℝ),0≤K→0≤γ→
      (∀n,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w n)≠0)→
      (∀n,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w n).1.1-truth)‖≤δ)→
      (∀n,(r n)^2+(w n)^2≤K*(1+(n:ℝ))^γ)→
      ∃C : ℝ,0<C ∧ ∀n,coordinateSquare (Paper002.closedTrajectory p q truth s₀ r w n)≤C*(1+(n:ℝ))^γ := by
  obtain ⟨M,δ,C,ρ,hM,hδ,hC,hρ,hρ1,hstep⟩:=actual_common_stable_energy p q truth hB
  refine ⟨δ,hδ,?_⟩
  intro s₀ r w K γ hK hγ hgain hball hforce
  let E:=fun n=>trueplantStateEnergy p q truth hB M (Paper002.closedRun p q truth s₀ r w n)
  let A:=E 0+C*K/(1-ρ)
  have hE : 0≤E 0:=trueplant_energy_nonnegative p q truth hB M _
  have hd : 0<1-ρ:=sub_pos.mpr hρ1
  have hA : 0≤A:=add_nonneg hE (div_nonneg (mul_nonneg hC.le hK) hd.le)
  have hp:=contractive_energy_power E (fun n=>(r n)^2+(w n)^2) ρ C K γ hρ.le hρ1 hC.le hK hγ hE
    (fun n=>hstep _ (r n) (w n) (hgain n) (hball n)) hforce
  let B:=((2:ℝ)^p)^2
  refine ⟨B*A*(1+2^γ)+1,by dsimp only [B];positivity,?_⟩
  intro n
  have hshift : (1+((n+1:ℕ):ℝ))^γ≤2^γ*(1+(n:ℝ))^γ:=by
    rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity : 0≤1+(n:ℝ))]
    apply Real.rpow_le_rpow (by positivity) _ hγ
    rw [Nat.cast_add,Nat.cast_one]
    have hn:=Nat.cast_nonneg (α:=ℝ) n
    nlinarith
  have hnext: E (n+1)≤A*(2^γ*(1+(n:ℝ))^γ):=
    (hp (n+1)).trans (mul_le_mul_of_nonneg_left hshift hA)
  have hb:=closed_regressor_two_energy_bound p q truth hB M hM s₀ r w n
  have hs:=mul_le_mul_of_nonneg_left (add_le_add (hp n) hnext) (sq_nonneg ((2:ℝ)^p))
  change _≤B*(E n+E (n+1)) at hb
  have hx:0≤(1+(n:ℝ))^γ:=Real.rpow_nonneg (by positivity) _
  dsimp only [B] at hb ⊢
  nlinarith only [hb,hs,hx]

theorem shifted_power_prefix_max {d : ℕ} (φ : ℕ→Vec d) (C γ : ℝ)
    (hC : 0≤C) (hγ : 0≤γ)
    (hφ : ∀n,coordinateSquare (φ n)≤C*(1+(n:ℝ))^γ) :
    prefixSquareMax φ =O[atTop] (fun n : ℕ=>(n:ℝ)^γ) := by
  apply IsBigO.of_bound (C*2^γ)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  rw [Real.norm_of_nonneg (prefix_max_nonnegative φ N),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
  apply (prefix_max_le_iff φ N _).mpr
  constructor
  · positivity
  · intro j hj
    have hNj : 1+(j:ℝ)≤2*(N:ℝ):=by
      have hj':(j:ℝ)<N:=by exact_mod_cast hj
      have hN':(1:ℝ)≤N:=by exact_mod_cast hN
      linarith
    have hp:=Real.rpow_le_rpow (by positivity : 0≤1+(j:ℝ)) hNj hγ
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg N)] at hp
    exact (hφ j).trans ((mul_le_mul_of_nonneg_left hp hC).trans_eq (by ring))

theorem source_parameter_ball_rates (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0) :
    ∃δ : ℝ,0<δ ∧ ∀(s₀ : Paper002.ClosedState p q)(r w : ℕ→ℝ)(K γ Y v : ℝ),
      s₀.1.2.PosDef→0≤K→0≤γ→γ<1→(∀n,|r n|≤Y)→
      (∀n,Paper002.closedGain p q (Paper002.closedRun p q truth s₀ r w n)≠0)→
      (∀n,‖WithLp.toLp 2 ((Paper002.closedRun p q truth s₀ r w n).1.1-truth)‖≤δ)→
      (∀n,(r n)^2+(w n)^2≤K*(1+(n:ℝ))^γ)→
      (fun N=>∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2/
        (1+leverage (Paper002.closedRun p q truth s₀ r w j).1.2 (Paper002.closedTrajectory p q truth s₀ r w j)))=O[atTop]
        (fun n=>Real.log (Real.exp 1+regressorEnergy (Paper002.closedTrajectory p q truth s₀ r w) n))→
      Tendsto (fun N=>(∑j∈Finset.range N,(w j)^2)/(N:ℝ)) atTop (nhds v)→
      (fun N=>∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2)=o[atTop] (fun N=>(N:ℝ)) ∧
      regressorEnergy (Paper002.closedTrajectory p q truth s₀ r w)=O[atTop] (fun N=>(N:ℝ)) := by
  obtain ⟨δ,hδ,hPower⟩:=source_parameter_ball_regressor_power p q truth hB
  refine ⟨δ,hδ,?_⟩
  intro s₀ r w K γ Y v hI hK hγ hγ1 hr hgain hball hforce hweighted hNoise
  obtain ⟨C,hC,hφ⟩:=hPower s₀ r w K γ hK hγ hgain hball hforce
  have hmax:=shifted_power_prefix_max (Paper002.closedTrajectory p q truth s₀ r w) C γ hC.le hγ hφ
  have hw' : (fun N=>∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2/
      (1+leverage (information s₀.1.2 (Paper002.closedTrajectory p q truth s₀ r w) j) (Paper002.closedTrajectory p q truth s₀ r w j)))=O[atTop]
      (fun n=>Real.log (Real.exp 1+regressorEnergy (Paper002.closedTrajectory p q truth s₀ r w) n)):=by
    simpa only [Paper002.closed_information] using hweighted
  have hR:=sublinear_prefix_max_implies_sublinear_loss s₀.1.2 (Paper002.closedTrajectory p q truth s₀ r w)
    (Paper002.closedResidual p q truth s₀ r w) hI γ hγ hγ1 hmax hw'
  exact ⟨hR,GramCov.source_residual_rate_regressor_bigO p q truth hB s₀ r w Y v hr hR hNoise⟩

end GramCov.Nonexit
