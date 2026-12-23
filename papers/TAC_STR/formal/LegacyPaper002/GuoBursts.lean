import LegacyPaper002.GuoGlobal

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace Paper002.Moment.GuoBursts
open FirStoppedScore GuoGlobal
universe u

noncomputable def physicalHistorySquare (p q : ℕ) (s : ClosedState p q) : ℝ :=
  (∑ i : Fin p, (s.2.1 i)^2)+(∑ j : Fin q, (s.2.2 j)^2)

theorem physical_history_square_nonneg (p q : ℕ) (s : ClosedState p q) :
    0 ≤ physicalHistorySquare p q s := by
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem closed_regressor_square_decomposition (p q : ℕ) (s : ClosedState p q) (u : ℝ) :
    coordinateSquare (closedRegressor p q s u) = physicalHistorySquare p q s+u^2 := by
  simp only [coordinateSquare,closedRegressor,Fin.sum_univ_add,Fin.sum_univ_succ,
    Fin.append_left,Fin.append_right,Fin.cons_zero,Fin.cons_succ]
  dsimp [physicalHistorySquare]
  ring

theorem ce_input_square_bound_off_bad (p q : ℕ) (s : ClosedState p q) (ref b : ℝ)
    (hb : b ≠ 0) (hclose : |closedGain p q s-b| < |b|/2) :
    closedInput p q s ref ^ 2 ≤ (8/b^2)*
      (ref^2+physicalHistorySquare p q s*coordinateSquare s.1.1) := by
  have hlow : |b|/2 ≤ |closedGain p q s| := by
    have h := abs_sub_abs_le_abs_sub b (closedGain p q s)
    rw [abs_sub_comm] at h
    linarith
  have hg : closedGain p q s ≠ 0 := by
    intro hzero
    rw [hzero,abs_zero] at hlow
    linarith [abs_pos.mpr hb]
  have hproduct : closedInput p q s ref*closedGain p q s =
      ref-closedRegressor p q s 0 ⬝ᵥs.1.1 := by
    dsimp [closedInput]
    exact div_mul_cancel₀ _ hg
  have hdot : (closedRegressor p q s 0 ⬝ᵥs.1.1)^2 ≤
      physicalHistorySquare p q s*coordinateSquare s.1.1 := by
    have h := dot_product_abs_le_euclidean (closedRegressor p q s 0) s.1.1
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,mul_pow,←coordinate_square_euclidean,←coordinate_square_euclidean,
      closed_regressor_square_decomposition] at hsq
    simpa only [zero_pow (by decide : (2:ℕ)≠0),add_zero] using hsq
  have hsqgain : b^2/4 ≤ closedGain p q s ^ 2 := by
    have h := pow_le_pow_left₀ (div_nonneg (abs_nonneg b) (by norm_num)) hlow 2
    rw [sq_abs] at h
    nlinarith [sq_abs b]
  have hsquare := congrArg (fun x : ℝ => x^2) hproduct
  change (closedInput p q s ref * closedGain p q s)^2 =
    (ref-closedRegressor p q s 0 ⬝ᵥs.1.1)^2 at hsquare
  rw [mul_pow] at hsquare
  have hsub : (ref-closedRegressor p q s 0 ⬝ᵥs.1.1)^2 ≤
      2*(ref^2+(closedRegressor p q s 0 ⬝ᵥs.1.1)^2) := by
    nlinarith [sq_nonneg (ref+closedRegressor p q s 0 ⬝ᵥs.1.1)]
  have hm := mul_le_mul_of_nonneg_left hsqgain (sq_nonneg (closedInput p q s ref))
  have hb2 : 0 < b^2 := sq_pos_of_ne_zero hb
  rw [show (8/b^2)*(ref^2+physicalHistorySquare p q s*coordinateSquare s.1.1)=
    (8*(ref^2+physicalHistorySquare p q s*coordinateSquare s.1.1))/b^2 by ring]
  apply (le_div_iff₀ hb2).2
  nlinarith

theorem eventual_two_term_bound_to_all (f G H : ℕ → ℝ)
    (hG : ∀ n, 0 ≤ G n) (hH : ∀ n, 1 ≤ H n)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᶠ n in atTop, f n ≤ C*G n+C*H n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n, f n ≤ D*G n+D*H n := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hb
  let A : ℝ := ∑ j ∈ Finset.range n₀, max (f j) 0
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => le_max_right _ _
  refine ⟨C+A, add_nonneg hC hA, fun n => ?_⟩
  by_cases hn : n₀ ≤ n
  · exact (hn₀ n hn).trans (by nlinarith [hG n,hH n])
  · have hh : f n ≤ A := (le_max_left (f n) 0).trans
      (Finset.single_le_sum (fun j _ => le_max_right (f j) 0)
        (Finset.mem_range.mpr (lt_of_not_ge hn)))
    exact hh.trans (by nlinarith [hG n,hH n])

theorem eventual_bad_input_ce_bound (p q : ℕ) (s : ℕ → ClosedState p q)
    (ref : ℕ → ℝ) (b Y γ : ℝ) (hb : b ≠ 0) (hY : 0 ≤ Y) (hγ : 0 ≤ γ)
    (href : ∀ n, |ref n| ≤ Y)
    (hest : (fun n => coordinateSquare (s n).1.1) =O[atTop]
      (fun n => Real.log (Real.exp 1+regressorEnergy (fun j => closedPhi p q (s j) (ref j)) n)))
    (hbad : ∀ᶠ n in atTop, |closedGain p q (s n)-b| ≥ |b|/2 →
      closedInput p q (s n) (ref n)^2 < (n:ℝ)^γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      coordinateSquare (closedPhi p q (s n) (ref n)) ≤
        C*Real.log (Real.exp 1+regressorEnergy (fun j => closedPhi p q (s j) (ref j)) n)*
          physicalHistorySquare p q (s n)+C*(1+(n:ℝ))^γ := by
  let g := fun n => Real.log (Real.exp 1+regressorEnergy (fun j => closedPhi p q (s j) (ref j)) n)
  have hg : ∀ n, 1 ≤ g n := fun n => log_energy_one _ n
  obtain ⟨D,hD,hDb⟩ := isBigO_global_bound (fun n => coordinateSquare (s n).1.1) g hg hest
  have hD' : ∀ n, coordinateSquare (s n).1.1 ≤ D*g n := fun n =>
    (le_abs_self _).trans (hDb n)
  let K : ℝ := 8/b^2
  have hK : 0 ≤ K := div_nonneg (by norm_num) (sq_nonneg _)
  let C : ℝ := 1+K*D+K*Y^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hH : ∀ n : ℕ, 1 ≤ (1+(n:ℝ))^γ := fun n =>
    Real.one_le_rpow (by have hh : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n; linarith) hγ
  have hG : ∀ n, 0 ≤ g n*physicalHistorySquare p q (s n) := fun n =>
    mul_nonneg (zero_le_one.trans (hg n)) (physical_history_square_nonneg _ _ _)
  have hev : ∀ᶠ n in atTop,
      coordinateSquare (closedPhi p q (s n) (ref n)) ≤
        C*(g n*physicalHistorySquare p q (s n))+C*(1+(n:ℝ))^γ := by
    filter_upwards [hbad] with n hn
    have hphys := physical_history_square_nonneg p q (s n)
    have hlog := hg n
    have hp := hH n
    have hdec := closed_regressor_square_decomposition p q (s n)
      (closedInput p q (s n) (ref n))
    change coordinateSquare (closedPhi p q (s n) (ref n)) = _ at hdec
    rw [hdec]
    have hCD : 1+K*D ≤ C := by dsimp [C]; nlinarith [mul_nonneg hK (sq_nonneg Y)]
    have hCY : K*Y^2 ≤ C := by dsimp [C]; nlinarith [mul_nonneg hK hD]
    by_cases hclose : |closedGain p q (s n)-b| < |b|/2
    · have hi := ce_input_square_bound_off_bad p q (s n) (ref n) b hb hclose
      have hr : (ref n)^2 ≤ Y^2 := by nlinarith [href n,abs_nonneg (ref n),sq_abs (ref n)]
      have hi' : closedInput p q (s n) (ref n)^2 ≤ K*(Y^2+physicalHistorySquare p q (s n)*(D*g n)) :=
        hi.trans (mul_le_mul_of_nonneg_left
          (add_le_add hr (mul_le_mul_of_nonneg_left (hD' n) hphys)) hK)
      have hgphys : physicalHistorySquare p q (s n) ≤ g n*physicalHistorySquare p q (s n) := by
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hCD (hG n)
      have hforce : K*Y^2 ≤ C*(1+(n:ℝ))^γ := hCY.trans (by nlinarith)
      nlinarith
    · have hi := le_of_lt (hn (le_of_not_gt hclose))
      have hpow : (n:ℝ)^γ ≤ (1+(n:ℝ))^γ :=
        Real.rpow_le_rpow (by positivity) (by linarith) hγ
      have hCone : 1 ≤ C := by dsimp [C]; nlinarith [mul_nonneg hK hD,mul_nonneg hK (sq_nonneg Y)]
      have hgphys : physicalHistorySquare p q (s n) ≤ C*(g n*physicalHistorySquare p q (s n)) := by
        have hh : 1 ≤ C*g n := by nlinarith
        nlinarith
      have hforce : (1+(n:ℝ))^γ ≤ C*(1+(n:ℝ))^γ := by nlinarith
      linarith
  obtain ⟨E,hE,hEb⟩ := eventual_two_term_bound_to_all _
    (fun n => g n*physicalHistorySquare p q (s n)) (fun n => (1+(n:ℝ))^γ)
    hG hH C hC hev
  refine ⟨E,hE,fun n => ?_⟩
  simpa only [g,mul_assoc] using hEb n

theorem regressor_energy_from_prefix_max {d : ℕ} (φ : ℕ → Vec d) (a : ℝ) (ha : 0 ≤ a)
    (hmax : prefixSquareMax φ =O[atTop] (fun n : ℕ => (n:ℝ)^a)) :
    regressorEnergy φ =O[atTop] (fun n : ℕ => (n:ℝ)^(a+1)) := by
  have hbound : regressorEnergy φ =O[atTop]
      (fun n : ℕ => 1+(n:ℝ)*prefixSquareMax φ n) := by
    apply isBigO_of_le
    intro n
    have hs : (∑ j ∈ Finset.range n, coordinateSquare (φ j)) ≤
        (n:ℝ)*prefixSquareMax φ n := by
      calc
        _ ≤ ∑ j ∈ Finset.range n, prefixSquareMax φ n := Finset.sum_le_sum fun j hj =>
          coordinate_le_prefix_max φ n j (Finset.mem_range.mp hj)
        _ = _ := by simp
    rw [Real.norm_of_nonneg (show 0 ≤ regressorEnergy φ n from
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)),
      Real.norm_of_nonneg (add_nonneg zero_le_one
        (mul_nonneg (Nat.cast_nonneg n) (prefix_max_nonnegative φ n)))]
    exact add_le_add_left hs 1
  have hone : (fun _ : ℕ => (1:ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)^(a+1)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa only [norm_one,one_mul,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using
      Real.one_le_rpow (show (1:ℝ) ≤ (n:ℝ) by exact_mod_cast hn) (by linarith : 0 ≤ a+1)
  have hm := (isBigO_refl (fun n : ℕ => (n:ℝ)) atTop).mul hmax
  have hm' : (fun n : ℕ => (n:ℝ)*prefixSquareMax φ n) =O[atTop]
      (fun n : ℕ => (n:ℝ)^(a+1)) := by
    apply hm.congr' EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.rpow_add (show (0:ℝ)<(n:ℝ) by exact_mod_cast hn),Real.rpow_one,mul_comm]
  exact hbound.trans (hone.add hm')

theorem log_of_polynomial_energy (r : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hr0 : ∀ n, 0 ≤ r n) (hr : r =O[atTop] (fun n : ℕ => (n:ℝ)^a)) :
    (fun n => Real.log (Real.exp 1+r n)) =O[atTop] (fun n : ℕ => Real.log n) := by
  obtain ⟨C,hC,hb⟩ := hr.exists_pos
  have hEC : 0 < Real.exp 1+C := by positivity
  have hEC1 : 1 ≤ Real.exp 1+C := by linarith [Real.one_le_exp (by norm_num : (0:ℝ)≤1)]
  have hEC0 := Real.log_nonneg hEC1
  apply IsBigO.of_bound (Real.log (Real.exp 1+C)+a)
  filter_upwards [hb.bound, (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually
    (eventually_ge_atTop (Real.exp 1))] with n hn hnlarge
  have hn1 : (1:ℝ) ≤ (n:ℝ) := (Real.one_le_exp (by norm_num)).trans hnlarge
  have hn0 : (0:ℝ) < (n:ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hp : 1 ≤ (n:ℝ)^a := Real.one_le_rpow hn1 ha
  have hnlog : 1 ≤ Real.log (n:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hnlarge
  have hbound : r n ≤ C*(n:ℝ)^a := by
    have hh : |r n| ≤ C*(n:ℝ)^a := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a)] using hn
    exact (le_abs_self _).trans hh
  have hupper : Real.exp 1+r n ≤ (Real.exp 1+C)*(n:ℝ)^a := by
    nlinarith [Real.exp_pos 1]
  have hlog := Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos 1) (hr0 n)) hupper
  rw [Real.log_mul hEC.ne' (Real.rpow_pos_of_pos hn0 a).ne',Real.log_rpow hn0] at hlog
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.one_le_exp (by norm_num : (0:ℝ)≤1),hr0 n])),
    Real.norm_of_nonneg (zero_le_one.trans hnlog)]
  nlinarith

theorem sublinear_prefix_max_implies_sublinear_loss {d : ℕ} (A : Mat d) (φ : ℕ → Vec d)
    (ε : ℕ → ℝ) (hA : A.PosDef) (a : ℝ) (ha : 0 ≤ a) (ha1 : a<1)
    (hmax : prefixSquareMax φ =O[atTop] (fun n : ℕ => (n:ℝ)^a))
    (hweighted : (fun N => ∑ j ∈ Finset.range N,
      ε j^2/(1+leverage (information A φ j) (φ j))) =O[atTop]
      (fun n => Real.log (Real.exp 1+regressorEnergy φ n))) :
    (fun N => ∑ j ∈ Finset.range N, ε j^2) =o[atTop] (fun n : ℕ => (n:ℝ)) := by
  have henergy := regressor_energy_from_prefix_max φ a ha hmax
  have hlog := log_of_polynomial_energy (regressorEnergy φ) (a+1) (by linarith)
    (fun n => add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) henergy
  have h := rls_loss_rate A φ ε hA atTop a 1 ha ha1
    tendsto_natCast_atTop_atTop hmax (hweighted.trans hlog)
  simpa only [Real.rpow_one] using h

end Paper002.Moment.GuoBursts
