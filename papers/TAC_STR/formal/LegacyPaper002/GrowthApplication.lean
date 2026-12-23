import LegacyPaper002.GrowthProduct
import LegacyPaper002.GrowthRLS
import LegacyPaper002.GuoBursts
import Paper.GrowthState

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder BigOperators
namespace Paper002.Moment.GrowthApplication
open FirStoppedScore GuoGlobal GuoBursts GrowthProduct GrowthRLS

theorem scalar_feedback_step (E E' x eps force ω Δ T L ρ C B A D F : ℝ)
    (hE : 0≤E) (hC : 0≤C) (hB : 0≤B) (hA : 0≤A) (hD : 0≤D) (hF : 0≤F)
    (hT : 1≤T) (hL : 1≤L) (hω0 : 0≤ω) (hΔ0 : 0≤Δ)
    (hω : ω≤A*L) (hΔ : Δ≤D)
    (hx : x≤B*L*E+B*T) (heps : eps≤ω*(2+Δ*x))
    (hforce : force≤F*T) (hstep : E'≤ρ*E+C*(eps+force)) :
    E'≤(ρ+C*B*ω*Δ*L)*E+C*(2*A+B*D*A+F)*T*L := by
  have hex := mul_le_mul_of_nonneg_left hx (mul_nonneg hω0 hΔ0)
  have hωT : ω≤A*T*L := hω.trans (by nlinarith [mul_nonneg hA (show 0≤L by linarith)])
  have hΔω := mul_le_mul hΔ hω hω0 hD
  have hΔωT := mul_le_mul_of_nonneg_left hΔω (mul_nonneg hB (show 0≤T by linarith))
  have hFT : F*T≤F*T*L := by nlinarith [mul_nonneg hF (show 0≤T by linarith)]
  have hsum : eps+force≤B*ω*Δ*L*E+(2*A+B*D*A+F)*T*L := by
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hsum hC
  nlinarith

theorem growth_from_scalar_energy {d : ℕ} (φ : ℕ → Vec d) (ε r w E H : ℕ → ℝ)
    (A₀ : Mat d) (hA₀ : A₀.PosDef) (ρ C M Cw Cf Cr γ : ℝ)
    (hρ0 : 0<ρ) (hρ1 : ρ<1) (hC : 0<C) (hM : 0≤M)
    (hCw : 0<Cw) (hCf : 0<Cf) (hCr : 0<Cr) (hγ : 0≤γ) (hγ1 : γ<1)
    (hE : ∀ n,0≤E n) (hH : ∀ n,0≤H n) (hHE : ∀ n,H n≤M*E n)
    (hweighted : ∀ n,(∑ j ∈ Finset.range (n+1),ε j^2/
      (1+leverage (information A₀ φ j) (φ j)))≤Cw*Real.log (Real.exp 1+regressorEnergy φ (n+1)))
    (hforcing : ∀ n,r n^2+w n^2≤Cf*(1+(n:ℝ))^γ)
    (hreg : ∀ n,coordinateSquare (φ n)≤Cr*Real.log (Real.exp 1+regressorEnergy φ n)*H n+Cr*(1+(n:ℝ))^γ)
    (hstep : ∀ n,E (n+1)≤ρ*E n+C*(ε n^2+r n^2+w n^2)) :
    ∃ a : ℝ,0≤a ∧ a<1 ∧ prefixSquareMax φ =O[atTop] (fun n : ℕ => (n:ℝ)^a) := by
  let ω := fun j => ε j^2/(1+leverage (information A₀ φ j) (φ j))
  let Δ := inverseTraceIncrement A₀ φ
  let W := growthEnvelope φ
  let L := fun n => Real.log (W n)
  have hω : ∀ j,0≤ω j := fun j => div_nonneg (sq_nonneg _)
    (denominator_positive _ _ (information_positive_all A₀ φ hA₀ j)).le
  have hΔ : ∀ j,0≤Δ j := inverse_trace_increment_nonnegative A₀ φ hA₀
  have hlogarg : ∀ n,0<Real.exp 1+regressorEnergy φ n := by
    intro n
    have hr : 0≤regressorEnergy φ n := add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact add_pos_of_pos_of_nonneg (Real.exp_pos 1) hr
  have hrawNext (n : ℕ) : Real.log (Real.exp 1+regressorEnergy φ (n+1))≤L n := by
    apply Real.log_le_log (hlogarg (n+1))
    dsimp [L,W,growthEnvelope]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL1 : ∀ n,1≤L n := fun n => (log_energy_one φ (n+1)).trans (hrawNext n)
  have hraw (n : ℕ) : Real.log (Real.exp 1+regressorEnergy φ n)≤L n := by
    apply Real.log_le_log (hlogarg n)
    dsimp [L,W,growthEnvelope]
    have hh := regressor_energy_monotone φ (Nat.le_succ n)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfull (n : ℕ) : (∑ j ∈ Finset.range (n+1),ω j)≤Cw*L n :=
    (hweighted n).trans (mul_le_mul_of_nonneg_left (hrawNext n) hCw.le)
  have hsingle (n : ℕ) : ω n≤Cw*L n := (Finset.single_le_sum (fun j _ => hω j)
    (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (hfull n)
  have hbudget (n : ℕ) : (∑ j ∈ Finset.range n,ω j)≤Cw*L n :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n)) (fun j hj hjn => hω j)).trans (hfull n)
  let D := Matrix.trace A₀⁻¹+1
  have hD : 0<D := by
    have hh := inverse_gain_square_sum A₀ φ hA₀ 0
    simp only [Finset.range_zero,Finset.sum_empty] at hh
    dsimp [D];linarith
  have hΔD (n : ℕ) : Δ n≤D := by
    have hh := (Finset.single_le_sum (fun j _ => hΔ j)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (inverse_gain_square_sum A₀ φ hA₀ (n+1))
    dsimp [D]
    linarith
  let B := Cr*M+Cr
  have hB : 0<B := add_pos_of_nonneg_of_pos (mul_nonneg hCr.le hM) hCr
  have hBM : Cr*M≤B := by dsimp [B];linarith
  have hBC : Cr≤B := by dsimp [B];nlinarith
  have hregB (n : ℕ) : coordinateSquare (φ n)≤B*L n*E n+B*(1+(n:ℝ))^γ := by
    have hlog0 : 0≤Real.log (Real.exp 1+regressorEnergy φ n) := zero_le_one.trans (log_energy_one φ n)
    have h1 := mul_le_mul_of_nonneg_left (hHE n) (mul_nonneg hCr.le hlog0)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hraw n) (mul_nonneg hCr.le hM)) (hE n)
    have h3 := mul_le_mul_of_nonneg_right hBM (mul_nonneg (zero_le_one.trans (hL1 n)) (hE n))
    have h4 := mul_le_mul_of_nonneg_right hBC
      (Real.rpow_nonneg (show (0:ℝ)≤1+(n:ℝ) by positivity) γ)
    nlinarith [hreg n]
  let Q := C*(2*Cw+B*D*Cw+Cf)
  have hQ : 0<Q := mul_pos hC (by positivity)
  let K := B+Q
  have hK : 0<K := add_pos hB hQ
  have hBK : B≤K := by dsimp [K];linarith
  have hQK : Q≤K := by dsimp [K];linarith
  apply sublinear_growth_from_state φ E ω Δ ρ (C*B) Cw K γ hρ0 hρ1
    (mul_pos hC hB) hCw hK hγ hγ1 (hE 0) hω hΔ
    (inverse_trace_increment_summable A₀ φ hA₀) hbudget
  · intro n
    have hT : 1≤(1+(n:ℝ))^γ := Real.one_le_rpow
      (by have hn := Nat.cast_nonneg (α := ℝ) n;linarith) hγ
    have hs := scalar_feedback_step (E n) (E (n+1)) (coordinateSquare (φ n)) (ε n^2)
      (r n^2+w n^2) (ω n) (Δ n) ((1+(n:ℝ))^γ) (L n) ρ C B Cw D Cf
      (hE n) hC.le hB.le hCw.le hD.le hCf.le hT (hL1 n) (hω n) (hΔ n)
      (hsingle n) (hΔD n) (hregB n) (residual_square_from_weighted A₀ φ hA₀ ε n)
      (hforcing n) (by simpa only [add_assoc] using hstep n)
    have hm := mul_le_mul_of_nonneg_right hQK
      (mul_nonneg (zero_le_one.trans hT) (zero_le_one.trans (hL1 n)))
    dsimp [Q] at hm
    dsimp [L,W] at hs
    nlinarith
  · intro n
    have h1 := mul_le_mul_of_nonneg_right hBK
      (mul_nonneg (zero_le_one.trans (hL1 n)) (hE n))
    have h2 := mul_le_mul_of_nonneg_right hBK
      (Real.rpow_nonneg (show (0:ℝ)≤1+(n:ℝ) by positivity) γ)
    dsimp [L,W] at hregB
    nlinarith [hregB n]

theorem physical_history_square_identification (p q : ℕ) (s : ClosedState p q) :
    physicalHistorySquare p q s =
      ‖WithLp.toLp 2 (GramCov.GrowthState.physicalHistory p q s)‖^2 := by
  rw [←coordinate_square_euclidean]
  simp only [physicalHistorySquare,GramCov.GrowthState.physicalHistory,
    coordinateSquare,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

theorem closed_growth_with_constants (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (Cw Cf Cr γ : ℝ) (hCw : 0<Cw) (hCf : 0<Cf) (hCr : 0<Cr) (hγ : 0≤γ) (hγ1 : γ<1)
    (hweighted : ∀ n,(∑ j ∈ Finset.range (n+1),(closedResidual p q truth s₀ r w j)^2/
      (1+leverage (closedRun p q truth s₀ r w j).1.2 (closedTrajectory p q truth s₀ r w j)))≤
      Cw*Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) (n+1)))
    (hforcing : ∀ n,r n^2+w n^2≤Cf*(1+(n:ℝ))^γ)
    (hreg : ∀ n,coordinateSquare (closedTrajectory p q truth s₀ r w n)≤
      Cr*Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) n)*
        physicalHistorySquare p q (closedRun p q truth s₀ r w n)+Cr*(1+(n:ℝ))^γ) :
    ∃ a : ℝ,0≤a ∧ a<1 ∧ prefixSquareMax (closedTrajectory p q truth s₀ r w) =O[atTop]
      (fun n : ℕ => (n:ℝ)^a) := by
  obtain ⟨M,C,ρ,hM,hC,hρ0,hρ1,hmodel⟩ :=
    GramCov.GrowthState.trueplant_closed_run_energy p q truth hB
  obtain ⟨hE,hHE,hstep⟩ := hmodel s₀ r w
  apply growth_from_scalar_energy (closedTrajectory p q truth s₀ r w)
    (closedResidual p q truth s₀ r w) r w
    (fun n => GramCov.GrowthState.trueplantStateEnergy p q truth hB M (closedRun p q truth s₀ r w n))
    (fun n => physicalHistorySquare p q (closedRun p q truth s₀ r w n))
    s₀.1.2 hA₀ ρ C (((2:ℝ)^p)^2) Cw Cf Cr γ hρ0 hρ1 hC (sq_nonneg _)
    hCw hCf hCr hγ hγ1 hE (fun n => physical_history_square_nonneg p q _)
  · intro n
    rw [physical_history_square_identification]
    exact hHE n
  · intro n
    simpa only [closed_information] using hweighted n
  · exact hforcing
  · exact hreg
  · exact hstep

theorem inclusive_prefix_rate {d : ℕ} (φ : ℕ → Vec d) (a : ℝ) (ha : 0≤a)
    (hmax : prefixSquareMax φ =O[atTop] (fun n : ℕ => (n:ℝ)^a)) :
    (fun n => prefixSquareMax φ (n+1)) =O[atTop] (fun n : ℕ => (n:ℝ)^a) := by
  have hs := hmax.comp_tendsto (tendsto_add_atTop_nat 1)
  have hb : (fun n : ℕ => ((n+1:ℕ):ℝ)^a) =O[atTop] (fun n : ℕ => (n:ℝ)^a) := by
    apply IsBigO.of_bound (2^a)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
    have hm := Real.rpow_le_rpow (show (0:ℝ)≤((n+1:ℕ):ℝ) by positivity)
      (show ((n+1:ℕ):ℝ)≤2*(n:ℝ) by push_cast;linarith) ha
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg n)] at hm
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (n+1)) a),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a)] using hm
  exact hs.trans hb

theorem original_growth (p q : ℕ) (truth : Vec (p+(q+1)))
    (hB : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (C γ : ℝ) (hγ : 0≤γ) (hγ1 : γ<1)
    (hweighted : ∀ n,(∑ j ∈ Finset.range (n+1),(closedResidual p q truth s₀ r w j)^2/
      (1+leverage (closedRun p q truth s₀ r w j).1.2 (closedTrajectory p q truth s₀ r w j)))≤
      C*Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) (n+1)))
    (hforcing : ∀ n,r n^2+w n^2≤C*(1+(n:ℝ))^γ)
    (hreg : ∀ n,coordinateSquare (closedTrajectory p q truth s₀ r w n)≤
      C*Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) n)*
        physicalHistorySquare p q (closedRun p q truth s₀ r w n)+C*(1+(n:ℝ))^γ) :
    ∃ a : ℝ,0≤a ∧ a<1 ∧ (fun n => prefixSquareMax (closedTrajectory p q truth s₀ r w) (n+1)) =O[atTop]
      (fun n : ℕ => (n:ℝ)^a) := by
  have hresult : ∃ a : ℝ,0≤a ∧ a<1 ∧ prefixSquareMax (closedTrajectory p q truth s₀ r w) =O[atTop]
      (fun n : ℕ => (n:ℝ)^a) := by
    have hC0 : 0≤C := by
      have h := hforcing 0
      simp only [Nat.cast_zero,add_zero,Real.one_rpow,mul_one] at h
      exact (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans h
    have hCp : 0<C+1 := by linarith
    apply closed_growth_with_constants p q truth hB s₀ hA₀ r w (C+1) (C+1) (C+1) γ
      hCp hCp hCp hγ hγ1
    · intro n
      exact (hweighted n).trans (by nlinarith [log_energy_one (closedTrajectory p q truth s₀ r w) (n+1)])
    · intro n
      exact (hforcing n).trans (by nlinarith [Real.rpow_nonneg (show (0:ℝ)≤1+(n:ℝ) by positivity) γ])
    · intro n
      have hphys := physical_history_square_nonneg p q (closedRun p q truth s₀ r w n)
      have hlog := log_energy_one (closedTrajectory p q truth s₀ r w) n
      have hpow := Real.rpow_nonneg (show (0:ℝ)≤1+(n:ℝ) by positivity) γ
      have hm := mul_nonneg (zero_le_one.trans hlog) hphys
      exact (hreg n).trans (by nlinarith)
  obtain ⟨a,ha,ha1,hmax⟩ := hresult
  exact ⟨a,ha,ha1,inclusive_prefix_rate _ a ha hmax⟩

end Paper002.Moment.GrowthApplication
