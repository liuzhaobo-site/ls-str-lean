import LegacyPaper002.GuoBurstsFinal

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder BigOperators
namespace Paper002.Moment.GuoEndpoint
open FirStoppedScore GuoGlobal GuoBursts GrowthProduct GrowthRLS GrowthApplication GrowthNoise

theorem fixed_endpoint_batch_energy {d : ℕ} (A : Mat d) (φ : ℕ → Vec d)
    (hA : A.PosDef) (N : ℕ) (e : Vec d) :
    (∑ j ∈ Finset.range N,(φ j ⬝ᵥe)^2)≤energy (information A φ N) e := by
  have hbase : 0≤e ⬝ᵥ(A*ᵥe) := by simpa only [star_trivial] using hA.posSemidef.2 e
  rw [energy,information_quadratic]
  exact le_add_of_nonneg_left hbase

theorem fixed_endpoint_prediction_bound {d : ℕ} (A : Mat d) (φ : ℕ → Vec d)
    (hA : A.PosDef) (N j : ℕ) (e : Vec d) (hj : j<N) :
    (φ j ⬝ᵥe)^2≤energy (information A φ N) e := by
  exact (Finset.single_le_sum (fun k _ => sq_nonneg (φ k ⬝ᵥe)) (Finset.mem_range.mpr hj)).trans
    (fixed_endpoint_batch_energy A φ hA N e)

theorem separated_gain_input_bound (p q : ℕ) (s : ClosedState p q)
    (u : ℝ) (e : Vec (p+(q+1))) (η V E : ℝ) (hη : 0<η)
    (hgain : η≤|e (Fin.natAdd p 0)|)
    (hprediction : (closedRegressor p q s u ⬝ᵥe)^2≤V) (herror : coordinateSquare e≤E) :
    u^2≤(2/η^2)*(V+physicalHistorySquare p q s*E) := by
  have hhist := physical_history_square_nonneg p q s
  have hdot : (closedRegressor p q s 0 ⬝ᵥe)^2≤physicalHistorySquare p q s*E := by
    have h := dot_product_abs_le_euclidean (closedRegressor p q s 0) e
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,mul_pow,←coordinate_square_euclidean,←coordinate_square_euclidean,
      closed_regressor_square_decomposition] at hsq
    simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left herror hhist)
  have hprod : (u*e (Fin.natAdd p 0))^2≤
      2*((closedRegressor p q s u ⬝ᵥe)^2+(closedRegressor p q s 0 ⬝ᵥe)^2) := by
    rw [closed_regressor_affine]
    nlinarith [sq_nonneg (u*e (Fin.natAdd p 0)+2*(closedRegressor p q s 0 ⬝ᵥe))]
  have hg := pow_le_pow_left₀ hη.le hgain 2
  rw [sq_abs] at hg
  have hm := mul_le_mul_of_nonneg_left hg (sq_nonneg u)
  rw [show (2/η^2)*(V+physicalHistorySquare p q s*E)=
    (2*(V+physicalHistorySquare p q s*E))/η^2 by ring]
  apply (le_div_iff₀ (sq_pos_of_pos hη)).2
  nlinarith

theorem coordinate_square_sub_bound {d : ℕ} (x y : Vec d) :
    coordinateSquare (x-y)≤2*(coordinateSquare x+coordinateSquare y) := by
  simp only [coordinateSquare,Pi.sub_apply,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i+y i)]

theorem actual_bad_endpoint_regressor_bound (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ) (η : ℝ) (hη : 0<η)
    (htotal : (fun n => energy (closedRun p q truth s₀ r w n).1.2
      ((closedRun p q truth s₀ r w n).1.1-truth)+coordinateSquare (closedRun p q truth s₀ r w n).1.1)
      =O[atTop] (fun n => Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) n))) :
    ∃ K : ℝ,0<K ∧ ∀ N : ℕ,
      η≤|closedGain p q (closedRun p q truth s₀ r w N)-truth (Fin.natAdd p 0)| → ∀ j<N,
      coordinateSquare (closedTrajectory p q truth s₀ r w j)≤
        K*Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) N)*
          (1+physicalHistorySquare p q (closedRun p q truth s₀ r w j)) := by
  let run := fun n => closedRun p q truth s₀ r w n
  let φ := closedTrajectory p q truth s₀ r w
  let g := fun n => Real.log (Real.exp 1+regressorEnergy φ n)
  obtain ⟨C,hC,hbound⟩ := isBigO_global_bound _ g (log_energy_one φ) htotal
  let D := 2*C+2*coordinateSquare truth
  have htruth : 0≤coordinateSquare truth := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD : 0≤D := by dsimp [D];positivity
  let A := 2/η^2
  have hA : 0<A := div_pos (by norm_num) (sq_pos_of_pos hη)
  let K := 1+A*(C+D)
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨K,hK,fun N hgain j hj => ?_⟩
  let e := (run N).1.1-truth
  let V := energy (run N).1.2 e
  have hV : 0≤V := by
    simpa only [V,e,run,energy,star_trivial] using
      (closed_information_positive p q truth s₀ hA₀ r w N).posSemidef.2 ((run N).1.1-truth)
  have hhat : 0≤coordinateSquare (run N).1.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : V+coordinateSquare (run N).1.1≤C*g N := (le_abs_self _).trans (hbound N)
  have hVs : V≤C*g N := by linarith
  have hhats : coordinateSquare (run N).1.1≤C*g N := by linarith
  have hg := log_energy_one φ N
  have he : coordinateSquare e≤D*g N := by
    have hh := coordinate_square_sub_bound (run N).1.1 truth
    dsimp [e,D]
    nlinarith
  have hpred : (closedTrajectory p q truth s₀ r w j ⬝ᵥe)^2≤V := by
    have h := fixed_endpoint_prediction_bound s₀.1.2 φ hA₀ N j e hj
    simpa only [φ,←closed_information,V,run] using h
  have hinput := separated_gain_input_bound p q (run j) (closedInput p q (run j) (r j)) e η
    (C*g N) (D*g N) hη hgain (hpred.trans hVs) he
  have hhist := physical_history_square_nonneg p q (run j)
  have hdec := closed_regressor_square_decomposition p q (run j) (closedInput p q (run j) (r j))
  change coordinateSquare (closedTrajectory p q truth s₀ r w j)=_ at hdec
  rw [hdec]
  change _≤K*g N*(1+physicalHistorySquare p q (run j))
  change _≤A*(C*g N+physicalHistorySquare p q (run j)*(D*g N)) at hinput
  have hAC : A*C≤K := by dsimp [K];nlinarith [mul_nonneg hA.le hD]
  have hAD : 1+A*D≤K := by dsimp [K];nlinarith [mul_nonneg hA.le hC]
  have h1 := mul_le_mul_of_nonneg_right hAC (zero_le_one.trans hg)
  have h2 := mul_le_mul_of_nonneg_right hAD
    (mul_nonneg (zero_le_one.trans hg) hhist)
  have h3 : physicalHistorySquare p q (run j)≤g N*physicalHistorySquare p q (run j) := by nlinarith
  nlinarith

end Paper002.Moment.GuoEndpoint
