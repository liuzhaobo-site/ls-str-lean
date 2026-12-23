import LegacyPaper002.BurstTrace

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint GrowthNoise EndpointFinal FirStoppedScore
universe u

theorem transformed_trace_energy_bound {d : ℕ} (Γ A : Mat d) (φ : ℕ → Vec d) :
    ∃ C : ℝ,0<C ∧ ∀ N,Matrix.trace (Γᵀ*information A φ N*Γ)≤C*regressorEnergy φ N := by
  let M := matrixAbsSum (Γ*Γᵀ)
  let B := |Matrix.trace (Γᵀ*A*Γ)|
  have hM : 0≤M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : 0≤B := abs_nonneg _
  refine ⟨B+M+1,by positivity,fun N => ?_⟩
  rw [transformed_information,information_trace]
  have hs : (∑ j∈Finset.range N,coordinateSquare (Γᵀ*ᵥφ j))≤M*∑ j∈Finset.range N,coordinateSquare (φ j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    simpa only [Matrix.transpose_transpose] using coordinate_square_matrix_bound Γᵀ (φ j)
  have hsum : 0≤∑ j∈Finset.range N,coordinateSquare (φ j) := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht := le_abs_self (Matrix.trace (Γᵀ*A*Γ))
  change Matrix.trace (Γᵀ*A*Γ)≤B at ht
  dsimp only [regressorEnergy]
  nlinarith only [hs,ht,hM,hB,hsum,mul_nonneg hB hsum]

theorem burst_energy_trace_from_rates (p q : ℕ) (truth : Vec (p+(q+1)))
    (Γ : Mat (p+(q+1))) (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (hgain : ∀ n,closedGain p q (closedRun p q truth s₀ r w n)≠0) (d : ℕ) (σ : ℝ)
    (l : Filter ℕ) (hl : Tendsto (fun n : ℕ => ((n:ℕ):ℝ)) l atTop)
    (hR : regressorEnergy (closedTrajectory p q truth s₀ r w)=O[l] (fun n : ℕ => ((n:ℕ):ℝ)))
    (hV : (fun n => energy (closedRun p q truth s₀ r w n).1.2 ((closedRun p q truth s₀ r w n).1.1-truth))=O[l]
      (fun n : ℕ => Real.log ((n:ℕ):ℝ)))
    (C : ℝ) (hC : 0<C)
    (hrows : ∀ᶠ n in l,(∑ j∈Finset.range d,w (n+j)^2)≤4*(d:ℝ)*σ^2 →
      ∀ j<d,coordinateSquare (closedTrajectory p q truth s₀ r w (n+j))≤
        C*(closedInput p q (closedRun p q truth s₀ r w n) (r n))^2*(Real.log (Real.exp 1+((n:ℕ):ℝ)))^j) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ n in l,(∑ j∈Finset.range d,w (n+j)^2)≤4*(d:ℝ)*σ^2 →
      energy (closedRun p q truth s₀ r w (n+d)).1.2 ((closedRun p q truth s₀ r w (n+d)).1.1-truth)≤
        K*Real.log (Real.exp 1+((n:ℕ):ℝ)) ∧
      Matrix.trace (Γᵀ*(closedRun p q truth s₀ r w (n+d)).1.2*Γ)≤
        K*(((n:ℕ):ℝ)+(closedInput p q (closedRun p q truth s₀ r w n) (r n))^2*
          (Real.log (Real.exp 1+((n:ℕ):ℝ)))^(d-1)) := by
  obtain ⟨CR,hCR,hRb⟩ := hR.exists_nonneg
  obtain ⟨CV,hCV,hVb⟩ := hV.exists_nonneg
  obtain ⟨CT,hCT,hT⟩ := transformed_trace_energy_bound Γ s₀.1.2 (closedTrajectory p q truth s₀ r w)
  let CM := matrixAbsSum (Γ*Γᵀ)+1
  have hCM : 0<CM := by
    have hM : 0≤matrixAbsSum (Γ*Γᵀ) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [CM];linarith
  let K := CV+4*(d:ℝ)*σ^2+CT*CR+(d:ℝ)*CM*C+1
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [hRb.bound,hVb.bound,hrows,hl.eventually (eventually_ge_atTop (Real.exp 1))] with n hnR hnV hnrows hn hnG
  let κ := Real.log (Real.exp 1+((n:ℕ):ℝ))
  let U := (closedInput p q (closedRun p q truth s₀ r w n) (r n))^2
  have hn0 : 0≤((n:ℕ):ℝ) := Nat.cast_nonneg n
  have hlog : 0≤Real.log ((n:ℕ):ℝ) := Real.log_nonneg ((Real.one_le_exp_iff.mpr zero_le_one).trans hn)
  have hκ : 1≤κ := by
    dsimp [κ]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_pos 1])
  have hlogκ : Real.log ((n:ℕ):ℝ)≤κ := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) hn) (by linarith [Real.exp_pos 1])
  have hV0 : energy (closedRun p q truth s₀ r w n).1.2 ((closedRun p q truth s₀ r w n).1.1-truth)≤CV*κ := by
    have hb : energy (closedRun p q truth s₀ r w n).1.2 ((closedRun p q truth s₀ r w n).1.1-truth)≤CV*Real.log ((n:ℕ):ℝ) :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,Real.norm_of_nonneg hlog] using hnV)
    exact hb.trans (mul_le_mul_of_nonneg_left hlogκ hCV)
  have hR0 : regressorEnergy (closedTrajectory p q truth s₀ r w) n≤CR*((n:ℕ):ℝ) := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,abs_of_nonneg hn0] using hnR)
  have hVfuture := closed_energy_on_burst_event p q truth s₀ hA₀ r w hgain n d σ hnG d le_rfl
  have hrows' : ∀ j<d,coordinateSquare (Γᵀ*ᵥclosedTrajectory p q truth s₀ r w (n+j))≤CM*C*U*κ^j := by
    intro j hj
    have hh := coordinate_square_matrix_bound Γᵀ (closedTrajectory p q truth s₀ r w (n+j))
    simp only [Matrix.transpose_transpose] at hh
    have hm : matrixAbsSum (Γ*Γᵀ)≤CM := by dsimp [CM];linarith
    have hc : 0≤coordinateSquare (closedTrajectory p q truth s₀ r w (n+j)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hh' := hh.trans (mul_le_mul_of_nonneg_right hm hc)
    have hb := mul_le_mul_of_nonneg_left (hnrows hnG j hj) hCM.le
    dsimp only [U,κ]
    nlinarith only [hh',hb]
  have htrace := information_trace_from_burst_rows (Γᵀ*s₀.1.2*Γ)
    (fun j => Γᵀ*ᵥclosedTrajectory p q truth s₀ r w j) n d κ U (CM*C) hκ (sq_nonneg _) (mul_nonneg hCM.le hC.le) hrows'
  rw [←transformed_information,←transformed_information,←closed_information,←closed_information] at htrace
  have hT0 := (hT n).trans (mul_le_mul_of_nonneg_left hR0 hCT.le)
  rw [←closed_information] at hT0
  have hcoefV : CV+4*(d:ℝ)*σ^2≤K := by dsimp [K];nlinarith only [mul_nonneg hCT.le hCR,mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hCM.le) hC.le]
  have hcoefT : CT*CR≤K := by dsimp [K];nlinarith only [hCV,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) (Nat.cast_nonneg d)) (sq_nonneg σ),mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hCM.le) hC.le]
  have hcoefU : (d:ℝ)*CM*C≤K := by dsimp [K];nlinarith only [hCV,mul_nonneg hCT.le hCR,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) (Nat.cast_nonneg d)) (sq_nonneg σ)]
  have hmV := mul_le_mul_of_nonneg_right hcoefV (zero_le_one.trans hκ)
  have hmT := mul_le_mul_of_nonneg_right hcoefT hn0
  have hU0 : 0≤U := sq_nonneg _
  have hmU := mul_le_mul_of_nonneg_right hcoefU (mul_nonneg hU0 (pow_nonneg (zero_le_one.trans hκ) (d-1)))
  have hnoiseκ := mul_le_mul_of_nonneg_left hκ (by positivity : 0≤4*(d:ℝ)*σ^2)
  constructor
  · change _≤K*κ
    nlinarith only [hVfuture,hV0,hmV,hnoiseκ]
  · change _≤K*(((n:ℕ):ℝ)+U*κ^(d-1))
    nlinarith only [htrace,hT0,hmT,hmU]

end Paper002.Moment.BurstWindow
