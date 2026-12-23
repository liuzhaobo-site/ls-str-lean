import LegacyPaper002.BurstRows

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GenuineNoise GuoGlobal GuoEndpoint

theorem physical_history_rate_from_prefix (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (l : Filter ℕ)
    (hl : Tendsto (fun n : ℕ => ((n:ℕ):ℝ)) l atTop) (γ Cf : ℝ) (hγ : 0≤γ) (hCf : 0≤Cf)
    (hnoise : ∀ n,w n^2≤Cf*(1+((n:ℕ):ℝ))^γ)
    (hmax : prefixSquareMax (closedTrajectory p q truth s₀ r w) =O[l] (fun n : ℕ => ((n:ℕ):ℝ)^γ)) :
    (fun n => GuoBursts.physicalHistorySquare p q (closedRun p q truth s₀ r w n)) =O[l]
      (fun n : ℕ => ((n:ℕ):ℝ)^γ) := by
  obtain ⟨C,hC,hCb⟩ := hmax.exists_nonneg
  let P := 1+2*coordinateSquare truth
  have hP : 0≤P := by
    have ht : 0≤coordinateSquare truth := Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp [P];positivity
  apply IsBigO.of_bound (P*C+2*Cf)
  filter_upwards [hCb.bound,hl.eventually (eventually_ge_atTop (1:ℝ))] with n hb hn
  have hnNat : 1≤n := by exact_mod_cast hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have hp := closed_physical_history_prefix_bound p q truth s₀ r w k
  have hw := hnoise k
  have heq : 1+(k:ℝ)=((k+1:ℕ):ℝ) := by push_cast;ring
  rw [heq] at hw
  have hmaxb : prefixSquareMax (closedTrajectory p q truth s₀ r w) (k+1)≤C*((k+1:ℕ):ℝ)^γ := by
    simpa only [Real.norm_of_nonneg (prefix_max_nonnegative _ _),Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hb
  have hm := mul_le_mul_of_nonneg_left hmaxb hP
  rw [Real.norm_of_nonneg (GuoBursts.physical_history_square_nonneg p q _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  change _≤(P*C+2*Cf)*((k+1:ℕ):ℝ)^γ
  change _≤P*prefixSquareMax (closedTrajectory p q truth s₀ r w) (k+1)+2*w k^2 at hp
  nlinarith only [hp,hw,hm]

theorem selected_burst_initial_conditions (H V U : ℕ → ℝ) (l : Filter ℕ)
    (hl : Tendsto (fun n : ℕ => ((n:ℕ):ℝ)) l atTop) (γ γ₁ M noise b : ℝ)
    (hγ : 0≤γ) (hγγ₁ : γ<γ₁) (hb : b≠0)
    (hH : H =O[l] (fun n : ℕ => ((n:ℕ):ℝ)^γ))
    (hV : V =O[l] (fun n : ℕ => Real.log ((n:ℕ):ℝ)))
    (hU : ∀ᶠ n in l,((n:ℕ):ℝ)^γ₁≤U n) :
    ∃ CV : ℝ,0≤CV ∧ ∀ᶠ n in l,
      1≤U n ∧ H n≤U n ∧ V n≤CV*Real.log (Real.exp 1+((n:ℕ):ℝ)) ∧
      2*(1+H n*M)*(V n+noise)≤(b^2/16)*U n := by
  have hlog : ∀ᶠ n in l,1≤Real.log ((n:ℕ):ℝ) := by
    filter_upwards [hl.eventually (eventually_ge_atTop (Real.exp 1))] with n hn
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hn
  have hone : (fun _ : ℕ => (1:ℝ)) =O[l] (fun n : ℕ => ((n:ℕ):ℝ)^γ) := by
    apply IsBigO.of_bound 1
    filter_upwards [hl.eventually (eventually_ge_atTop (1:ℝ))] with n hn
    simpa only [norm_one,one_mul,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) γ)] using Real.one_le_rpow hn hγ
  have honelog : (fun _ : ℕ => (1:ℝ)) =O[l] (fun n : ℕ => Real.log ((n:ℕ):ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [hlog] with n hn
    simpa only [norm_one,one_mul,Real.norm_of_nonneg (zero_le_one.trans hn)] using hn
  have hconst : (fun _ : ℕ => noise) =O[l] (fun n : ℕ => Real.log ((n:ℕ):ℝ)) :=
    (isBigO_const_one ℝ noise l : (fun _ : ℕ => noise)=O[l] (fun _ => (1:ℝ))).trans honelog
  have hproduct : (fun n => 2*(1+M*H n)*(V n+noise)) =O[l]
      (fun n : ℕ => ((n:ℕ):ℝ)^γ*Real.log ((n:ℕ):ℝ)) := by
    simpa only [mul_assoc] using ((hone.add (hH.const_mul_left M)).mul (hV.add hconst)).const_mul_left 2
  have hsmall := hproduct.trans_isLittleO (log_absorption_along l γ γ₁ hγγ₁ hl)
  have hpdom : (fun n : ℕ => ((n:ℕ):ℝ)^γ) =O[l] (fun n : ℕ => ((n:ℕ):ℝ)^γ*Real.log ((n:ℕ):ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [hlog] with n hn
    have hp : 0≤((n:ℕ):ℝ)^γ := Real.rpow_nonneg (Nat.cast_nonneg n) γ
    rw [Real.norm_of_nonneg hp,Real.norm_of_nonneg (mul_nonneg hp (zero_le_one.trans hn)),one_mul]
    nlinarith only [mul_nonneg hp (by linarith : 0≤Real.log ((n:ℕ):ℝ)-1)]
  have hHsmall := (hH.trans hpdom).trans_isLittleO (log_absorption_along l γ γ₁ hγγ₁ hl)
  obtain ⟨CV,hCV,hCVb⟩ := hV.exists_nonneg
  refine ⟨CV,hCV,?_⟩
  filter_upwards [hU,hHsmall.eventuallyLE,hsmall.bound (show (0:ℝ)<b^2/16 from div_pos (sq_pos_of_ne_zero hb) (by norm_num)),
    hCVb.bound,hlog,hl.eventually (eventually_ge_atTop (1:ℝ))] with n hnU hnH hnF hnV hnlog hn1
  have hp0 : 0≤((n:ℕ):ℝ)^γ₁ := Real.rpow_nonneg (Nat.cast_nonneg n) γ₁
  have hp1 : 1≤((n:ℕ):ℝ)^γ₁ := Real.one_le_rpow hn1 (hγ.trans hγγ₁.le)
  have hHb : H n≤((n:ℕ):ℝ)^γ₁ := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,abs_of_nonneg hp0] using hnH)
  have hFb : 2*(1+M*H n)*(V n+noise)≤(b^2/16)*((n:ℕ):ℝ)^γ₁ := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,abs_of_nonneg hp0] using hnF)
  have hVb : V n≤CV*Real.log ((n:ℕ):ℝ) := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hnlog)] using hnV)
  have hlogκ : Real.log ((n:ℕ):ℝ)≤Real.log (Real.exp 1+((n:ℕ):ℝ)) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one hn1) (by linarith [Real.exp_pos 1])
  refine ⟨hp1.trans hnU,hHb.trans hnU,hVb.trans (mul_le_mul_of_nonneg_left hlogκ hCV),?_⟩
  have hm := mul_le_mul_of_nonneg_left hnU (show (0:ℝ)≤b^2/16 from div_nonneg (sq_nonneg b) (by norm_num))
  nlinarith only [hFb,hm]

theorem actual_rows_from_endpoint_rates (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (hA₀ : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (hgain : ∀ n,closedGain p q (closedRun p q truth s₀ r w n)≠0)
    (hb : truth (Fin.natAdd p 0)≠0) (d : ℕ) (Y σ γ γ₁ Cf : ℝ)
    (hr : ∀ n,|r n|≤Y) (hγ : 0≤γ) (hγγ₁ : γ<γ₁) (hCf : 0≤Cf)
    (hnoise : ∀ n,w n^2≤Cf*(1+((n:ℕ):ℝ))^γ) (l : Filter ℕ)
    (hl : Tendsto (fun n : ℕ => ((n:ℕ):ℝ)) l atTop)
    (hmax : prefixSquareMax (closedTrajectory p q truth s₀ r w)=O[l] (fun n : ℕ => ((n:ℕ):ℝ)^γ))
    (hV : (fun n => energy (closedRun p q truth s₀ r w n).1.2 ((closedRun p q truth s₀ r w n).1.1-truth))=O[l]
      (fun n : ℕ => Real.log ((n:ℕ):ℝ)))
    (hU : ∀ᶠ n in l,((n:ℕ):ℝ)^γ₁≤(closedInput p q (closedRun p q truth s₀ r w n) (r n))^2) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ n in l,
      (∑ j∈Finset.range d,w (n+j)^2)≤4*(d:ℝ)*σ^2 →
      (∀ j<d,coordinateSquare (closedTrajectory p q truth s₀ r w (n+j))≤
        C*(closedInput p q (closedRun p q truth s₀ r w n) (r n))^2*(Real.log (Real.exp 1+((n:ℕ):ℝ)))^j) ∧
      GuoBursts.physicalHistorySquare p q (closedRun p q truth s₀ r w (n+d))≤
        C*(closedInput p q (closedRun p q truth s₀ r w n) (r n))^2*(Real.log (Real.exp 1+((n:ℕ):ℝ)))^(d-1) := by
  have hH := physical_history_rate_from_prefix p q truth s₀ r w l hl γ Cf hγ hCf hnoise hmax
  obtain ⟨CV,hCV,hinitial⟩ := selected_burst_initial_conditions
    (fun n => GuoBursts.physicalHistorySquare p q (closedRun p q truth s₀ r w n))
    (fun n => energy (closedRun p q truth s₀ r w n).1.2 ((closedRun p q truth s₀ r w n).1.1-truth))
    (fun n => (closedInput p q (closedRun p q truth s₀ r w n) (r n))^2)
    l hl γ γ₁ (matrixAbsSum s₀.1.2⁻¹) (4*(d:ℝ)*σ^2) (truth (Fin.natAdd p 0)) hγ hγγ₁ hb hH hV hU
  obtain ⟨C,hC,hrows⟩ := actual_finite_burst_rows p q truth s₀ hA₀ r w hgain hb d Y σ CV 1 hr hCV zero_le_one
  refine ⟨C,hC,?_⟩
  filter_upwards [hinitial] with n hn hnG
  have hκ : 1≤Real.log (Real.exp 1+((n:ℕ):ℝ)) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (by have hn := Nat.cast_nonneg (α:=ℝ) n;linarith : Real.exp 1≤Real.exp 1+((n:ℕ):ℝ))
  exact hrows n _ hκ hn.1 (by simpa only [one_mul] using hn.2.1) hn.2.2.1 hnG hn.2.2.2

end Paper002.Moment.BurstWindow
