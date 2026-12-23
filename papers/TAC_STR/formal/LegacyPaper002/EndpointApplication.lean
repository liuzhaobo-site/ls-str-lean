import LegacyPaper002.EndpointState
import LegacyPaper002.GuoEndpoint

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder BigOperators
namespace Paper002.Moment.EndpointApplication
open FirStoppedScore GuoGlobal GuoBursts GrowthProduct GrowthRLS GrowthApplication GrowthNoise GuoEndpoint EndpointProduct EndpointState

theorem actual_bad_endpoint_max_of_energy (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (η Cf γ₀ : ℝ) (hη : 0<η) (hCf : 0<Cf) (hγ₀ : 0≤γ₀)
    (htotal : (fun n => energy (closedRun p q truth s₀ r w n).1.2
      ((closedRun p q truth s₀ r w n).1.1-truth)+coordinateSquare (closedRun p q truth s₀ r w n).1.1)
      =O[atTop] (fun n => Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) n)))
    (hweighted : (fun N => ∑ j ∈ Finset.range N,(closedResidual p q truth s₀ r w j)^2/
      (1+leverage (closedRun p q truth s₀ r w j).1.2 (closedTrajectory p q truth s₀ r w j)))
      =O[atTop] (fun n => Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) n)))
    (hforcing : ∀ n,r n^2+w n^2≤Cf*(1+(n:ℝ))^γ₀)
    (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ,0<K ∧ ∀ N : ℕ,
      η≤|closedGain p q (closedRun p q truth s₀ r w N)-truth (Fin.natAdd p 0)| →
      prefixSquareMax (closedTrajectory p q truth s₀ r w) N≤
        K*(Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) N)^ε*(1+(N:ℝ))^γ₀ := by
  let φ := closedTrajectory p q truth s₀ r w
  let residual := closedResidual p q truth s₀ r w
  let g := fun n => Real.log (Real.exp 1+regressorEnergy φ n)
  let ω := fun j => residual j^2/(1+leverage (information s₀.1.2 φ j) (φ j))
  let Δ := inverseTraceIncrement s₀.1.2 φ
  have hω : ∀ j,0≤ω j := fun j => div_nonneg (sq_nonneg _)
    (denominator_positive _ _ (information_positive_all s₀.1.2 φ hA₀ j)).le
  have hΔ : ∀ j,0≤Δ j := inverse_trace_increment_nonnegative s₀.1.2 φ hA₀
  have hw : (fun N => ∑ j ∈ Finset.range N,ω j) =O[atTop] g := by
    simpa only [closed_information] using hweighted
  obtain ⟨A₀,hA₀0,hAbound⟩ := isBigO_global_bound _ g (log_energy_one φ) hw
  let A := A₀+1
  have hA : 0<A := by dsimp [A];linarith
  have hbudget (N : ℕ) : (∑ j ∈ Finset.range N,ω j)≤A*g N := by
    have hh := (le_abs_self _).trans (hAbound N)
    dsimp [A]
    nlinarith [log_energy_one φ N]
  let D := Matrix.trace s₀.1.2⁻¹+1
  have hD : 0<D := by
    have hh := inverse_gain_square_sum s₀.1.2 φ hA₀ 0
    simp only [Finset.range_zero,Finset.sum_empty] at hh
    dsimp [D];linarith
  have hΔD (j : ℕ) : Δ j≤D := by
    have hh := (Finset.single_le_sum (fun k _ => hΔ k) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
      (inverse_gain_square_sum s₀.1.2 φ hA₀ (j+1))
    dsimp [D];linarith
  obtain ⟨B,hBpos,hreg⟩ := actual_bad_endpoint_regressor_bound p q truth s₀ hA₀ r w η hη htotal
  obtain ⟨M,C,ρ,hM,hC,hρ0,hρ1,hmodel⟩ := GramCov.GrowthState.trueplant_closed_run_energy p q truth hB
  obtain ⟨hE,hSE,hstep⟩ := hmodel s₀ r w
  let E := fun j => GramCov.GrowthState.trueplantStateEnergy p q truth hB M (closedRun p q truth s₀ r w j)
  let S := fun j => physicalHistorySquare p q (closedRun p q truth s₀ r w j)
  have hSE' : ∀ j,S j≤((2:ℝ)^p)^2*E j := by
    intro j
    dsimp [S,E]
    rw [physical_history_square_identification]
    exact hSE j
  have heps (j : ℕ) : residual j^2≤ω j*(2+Δ j*coordinateSquare (φ j)) :=
    residual_square_from_weighted s₀.1.2 φ hA₀ residual j
  have hstep' : ∀ j,E (j+1)≤ρ*E j+C*(residual j^2+(r j^2+w j^2)) := by
    intro j
    simpa only [add_assoc] using hstep j
  obtain ⟨Q,hQ,hmax⟩ := endpoint_regressor_max_from_state φ E S ω Δ
    (fun j => residual j^2) (fun j => r j^2+w j^2) ρ C A B (((2:ℝ)^p)^2) D ε
    hρ0 hρ1 hC hA hBpos (sq_nonneg _) hD.le hε hE
    (fun j => physical_history_square_nonneg p q _) hSE' hω hΔ hΔD
    (inverse_trace_increment_summable s₀.1.2 φ hA₀) heps hstep'
  refine ⟨Q*(1+Cf),mul_pos hQ (by linarith),fun N hgain => ?_⟩
  have hT : 1≤(1+(N:ℝ))^γ₀ := Real.one_le_rpow
    (by have hn := Nat.cast_nonneg (α := ℝ) N;linarith) hγ₀
  have hF : ∀ j<N,r j^2+w j^2≤Cf*(1+(N:ℝ))^γ₀ := by
    intro j hj
    exact (hforcing j).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (show (0:ℝ)≤1+(j:ℝ) by positivity)
        (by have hh : (j:ℝ)≤(N:ℝ) := by exact_mod_cast hj.le
            linarith) hγ₀) hCf.le)
  have hh := hmax N (g N) ((1+(N:ℝ))^γ₀) Cf (log_energy_one φ N) hT hCf
    (hbudget N) hF (hreg N hgain)
  have hbase : 0<Real.exp 1+regressorEnergy φ N := by
    have hr : 0≤regressorEnergy φ N := add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    positivity
  have he : Real.exp (ε*g N)=(Real.exp 1+regressorEnergy φ N)^ε := by
    rw [Real.rpow_def_of_pos hbase]
    dsimp [g]
    congr 1
    ring
  rw [he] at hh
  exact hh

end Paper002.Moment.EndpointApplication
