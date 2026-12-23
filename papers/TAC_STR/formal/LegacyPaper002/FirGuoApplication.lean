import LegacyPaper002.FirRates

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace Paper002.Moment.FirStoppedScore
universe u

theorem closed_residual_prediction_square (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (n : ℕ)
    (hgain : closedGain p q (closedRun p q truth s₀ r w n) ≠ 0) :
    closedResidual p q truth s₀ r w n ^ 2 =
      (closedTrajectory p q truth s₀ r w n ⬝ᵥ
        ((closedRun p q truth s₀ r w n).1.1-truth)) ^ 2 := by
  have hce := closed_ce p q (closedRun p q truth s₀ r w n) (r n) hgain
  change closedTrajectory p q truth s₀ r w n ⬝ᵥ
    (closedRun p q truth s₀ r w n).1.1 = r n at hce
  simp only [closedResidual, dotProduct_sub, hce]
  ring

theorem inverse_bias_potential_step {d : ℕ} (S : Mat d) (φ u : Vec d)
    (hS : S.PosDef) :
    (φ ⬝ᵥ (S⁻¹ *ᵥ u))^2 / (1+leverage S φ) =
      u ⬝ᵥ (S⁻¹ *ᵥ u) - u ⬝ᵥ ((informationNext S φ)⁻¹ *ᵥ u) := by
  let e := S⁻¹ *ᵥ u
  let f := update S e φ 0
  have he : S *ᵥ e = u := inverse_action S u hS
  have hf : informationNext S φ *ᵥ f = u := by
    dsimp [f]
    rw [update_normal S e φ 0 hS, he, zero_smul, add_zero]
  have hf' : f = (informationNext S φ)⁻¹ *ᵥ u := by
    have hh := congrArg (fun v => (informationNext S φ)⁻¹ *ᵥ v) hf
    change (informationNext S φ)⁻¹ *ᵥ ((informationNext S φ) *ᵥ f) =
      (informationNext S φ)⁻¹ *ᵥ u at hh
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (ne_of_gt (information_positive S φ hS).det_pos)), one_mulVec] at hh
    exact hh
  have henergy := error_energy S e φ 0 hS
  change energy (informationNext S φ) f = _ at henergy
  have heq : energy S e = u ⬝ᵥ (S⁻¹ *ᵥ u) := by
    rw [energy, he, dotProduct_comm]
  have hfq : energy (informationNext S φ) f = u ⬝ᵥ ((informationNext S φ)⁻¹ *ᵥ u) := by
    rw [energy, hf, hf', dotProduct_comm]
  rw [heq, hfq] at henergy
  dsimp [e] at henergy
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub, neg_sq, add_zero] at henergy
  linarith

theorem inverse_bias_square_sum {d : ℕ} (A₀ : Mat d) (φ : ℕ → Vec d) (u : Vec d)
    (hA : A₀.PosDef) (N : ℕ) :
    (∑ j ∈ Finset.range N, (φ j ⬝ᵥ ((information A₀ φ j)⁻¹ *ᵥ u))^2 /
      (1+leverage (information A₀ φ j) (φ j))) ≤ u ⬝ᵥ (A₀⁻¹ *ᵥ u) := by
  have heq : (∑ j ∈ Finset.range N, (φ j ⬝ᵥ ((information A₀ φ j)⁻¹ *ᵥ u))^2 /
      (1+leverage (information A₀ φ j) (φ j))) =
      u ⬝ᵥ (A₀⁻¹ *ᵥ u) - u ⬝ᵥ ((information A₀ φ N)⁻¹ *ᵥ u) := by
    induction N with
    | zero => simp [information]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, inverse_bias_potential_step _ _ _
        (information_positive_all A₀ φ hA n), information_successor]
      ring
  rw [heq]
  exact sub_le_self _ (by simpa only [star_trivial] using
    (information_positive_all A₀ φ hA N).inv.posSemidef.2 u)

theorem inverse_gain_square_sum {d : ℕ} (A₀ : Mat d) (φ : ℕ → Vec d)
    (hA : A₀.PosDef) (N : ℕ) :
    (∑ j ∈ Finset.range N, coordinateSquare ((information A₀ φ j)⁻¹ *ᵥ φ j) /
      (1+leverage (information A₀ φ j) (φ j))) ≤ Matrix.trace A₀⁻¹ := by
  classical
  have hp (j : ℕ) (i : Fin d) :
      φ j ⬝ᵥ ((information A₀ φ j)⁻¹ *ᵥ Pi.single i 1) =
      ((information A₀ φ j)⁻¹ *ᵥ φ j) i := by
    rw [symmetric_action _ _ _ (information_positive_all A₀ φ hA j).inv,
      single_one_dotProduct]
  calc
    _ = ∑ i : Fin d, ∑ j ∈ Finset.range N,
        (φ j ⬝ᵥ ((information A₀ φ j)⁻¹ *ᵥ Pi.single i 1))^2 /
          (1+leverage (information A₀ φ j) (φ j)) := by
      simp_rw [hp, coordinateSquare, Finset.sum_div]
      exact Finset.sum_comm
    _ ≤ ∑ i : Fin d, (Pi.single i 1) ⬝ᵥ (A₀⁻¹ *ᵥ Pi.single i 1) :=
      Finset.sum_le_sum fun i _ => inverse_bias_square_sum A₀ φ (Pi.single i 1) hA N
    _ = Matrix.trace A₀⁻¹ := by simp [Matrix.trace, Matrix.diag]

theorem coordinate_square_add_bound {d : ℕ} (x y : Vec d) :
    coordinateSquare (x+y) ≤ 2*(coordinateSquare x+coordinateSquare y) := by
  simp only [coordinateSquare, Pi.add_apply, mul_add, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i-y i)]

theorem coordinate_square_matrix_bound {d : ℕ} (C : Mat d) (x : Vec d) :
    coordinateSquare (C*ᵥx) ≤ matrixAbsSum (Cᵀ*C)*coordinateSquare x := by
  have h := quadratic_coordinate_bound (Cᵀ*C) x
  have he := congruence_pairing C 1 x x
  simp only [Matrix.mul_one, one_mulVec] at he
  rw [he] at h
  simpa only [coordinateSquare,dotProduct,pow_two] using h

theorem isBigO_global_bound (f g : ℕ → ℝ) (hg : ∀ n, 1 ≤ g n)
    (hfg : f =O[atTop] g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |f n| ≤ C*g n := by
  obtain ⟨C, hC, hb⟩ := hfg.exists_pos
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hb.bound
  let A : ℝ := ∑ j ∈ Finset.range n₀, |f j|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C+A, by positivity, fun n => ?_⟩
  by_cases hn : n₀ ≤ n
  · have hh : |f n| ≤ C*g n := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hg n))] using hn₀ n hn
    exact hh.trans (by nlinarith [hg n])
  · have hh : |f n| ≤ A := Finset.single_le_sum (fun j _ => abs_nonneg (f j))
      (Finset.mem_range.mpr (lt_of_not_ge hn))
    exact hh.trans (by nlinarith [hg n])

theorem inverse_gain_unweighted_square_sum {d : ℕ} (A₀ : Mat d) (φ : ℕ → Vec d)
    (hA : A₀.PosDef) (B : ℝ) (hφ : ∀ n, coordinateSquare (φ n) ≤ B) (N : ℕ) :
    (∑ j ∈ Finset.range N, coordinateSquare ((information A₀ φ j)⁻¹ *ᵥ φ j)) ≤
      (1+matrixAbsSum A₀⁻¹*B)*Matrix.trace A₀⁻¹ := by
  let v := fun j => (information A₀ φ j)⁻¹ *ᵥ φ j
  have hC : 0 ≤ matrixAbsSum A₀⁻¹ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : 0 ≤ B := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hφ 0)
  have h := weighted_loss_to_loss (fun j => ‖WithLp.toLp 2 (v j)‖)
    (fun j => leverage (information A₀ φ j) (φ j)) N (matrixAbsSum A₀⁻¹*B)
    (fun j _ => leverage_nonnegative _ _ (information_positive_all A₀ φ hA j))
    (fun j _ => (rls_leverage_coordinate_bound A₀ φ hA j).trans
      (mul_le_mul_of_nonneg_left (hφ j) hC))
  simp_rw [← coordinate_square_euclidean] at h
  exact h.trans (mul_le_mul_of_nonneg_left (inverse_gain_square_sum A₀ φ hA N)
    (by positivity))

theorem inverse_perturbation_rate {d : ℕ} (A₀ : Mat d) (φ u : ℕ → Vec d)
    (hA : A₀.PosDef) (B K : ℝ) (hK : 0 ≤ K) (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) (hgm : Monotone g)
    (hφ : ∀ n, coordinateSquare (φ n) ≤ B)
    (hu : ∀ n, coordinateSquare (u n) ≤ K*g n) :
    (fun N => ∑ j ∈ Finset.range N,
      (φ j ⬝ᵥ ((information A₀ φ j)⁻¹ *ᵥ u j))^2) =O[atTop] g := by
  let T := (1+matrixAbsSum A₀⁻¹*B)*Matrix.trace A₀⁻¹
  apply IsBigO.of_bound (K*T)
  apply Eventually.of_forall
  intro N
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.norm_of_nonneg (hg N)]
  have hpair (j : ℕ) :
      (φ j ⬝ᵥ ((information A₀ φ j)⁻¹ *ᵥ u j))^2 ≤
        coordinateSquare ((information A₀ φ j)⁻¹ *ᵥ φ j)*coordinateSquare (u j) := by
    have h' := dot_product_abs_le_euclidean ((information A₀ φ j)⁻¹ *ᵥ φ j) (u j)
    rw [symmetric_action _ _ _ (information_positive_all A₀ φ hA j).inv,
      dotProduct_comm (u j)]
    rw [← sq_abs, coordinate_square_euclidean, coordinate_square_euclidean]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h' 2
    nlinarith
  calc
    _ ≤ ∑ j ∈ Finset.range N,
        coordinateSquare ((information A₀ φ j)⁻¹ *ᵥ φ j)*(K*g N) := by
      apply Finset.sum_le_sum
      intro j hj
      apply (hpair j).trans
      exact mul_le_mul_of_nonneg_left ((hu j).trans
        (mul_le_mul_of_nonneg_left (hgm (Finset.mem_range.mp hj).le) hK))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = (K*g N)*(∑ j ∈ Finset.range N,
        coordinateSquare ((information A₀ φ j)⁻¹ *ᵥ φ j)) := by rw [Finset.mul_sum];congr 1;ext j;ring
    _ ≤ (K*g N)*T := mul_le_mul_of_nonneg_left
      (inverse_gain_unweighted_square_sum A₀ φ hA B hφ N) (mul_nonneg hK (hg N))
    _ = _ := by ring

theorem identity_information_lower {d : ℕ} (φ : ℕ → Vec d) (n : ℕ) (x : Vec d) :
    coordinateSquare x ≤ energy (information 1 φ n) x := by
  rw [energy, information_quadratic, one_mulVec]
  have he : x ⬝ᵥ x = coordinateSquare x := by simp [coordinateSquare,dotProduct,pow_two]
  rw [he]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem prior_difference_normal {d : ℕ} (A₀ : Mat d) (φ : ℕ → Vec d)
    (e f z : ℕ → Vec d) (e₀ truth : Vec d) (hA : A₀.PosDef)
    (he : ∀ n, information A₀ φ n *ᵥ e n = A₀ *ᵥ e₀ + z n)
    (hf : ∀ n, information 1 φ n *ᵥ f n = z n-truth) (n : ℕ) :
    e n = f n + (information A₀ φ n)⁻¹ *ᵥ
      ((A₀ *ᵥ e₀+truth)+(1-A₀)*ᵥ f n) := by
  let S := information A₀ φ n
  let C : Mat d := 1-A₀
  have hST : information 1 φ n = S+C := by dsimp [S,C,information];abel
  have hz : z n = information 1 φ n *ᵥ f n + truth := by
    exact (sub_eq_iff_eq_add).mp (hf n).symm
  have hEq : S *ᵥ e n = S *ᵥ f n + ((A₀ *ᵥ e₀+truth)+C*ᵥ f n) := by
    rw [he n,hz,hST,add_mulVec]
    abel
  have hi := congrArg (fun v => S⁻¹ *ᵥ v) hEq
  change S⁻¹ *ᵥ (S*ᵥ e n) = S⁻¹ *ᵥ (S*ᵥ f n+_) at hi
  rw [mulVec_add,mulVec_mulVec,mulVec_mulVec,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (ne_of_gt (information_positive_all A₀ φ hA n).det_pos)),one_mulVec,one_mulVec] at hi
  exact hi

theorem initial_prior_transfer {d : ℕ} (A₀ : Mat d) (φ : ℕ → Vec d)
    (e f z : ℕ → Vec d) (e₀ truth : Vec d) (hA : A₀.PosDef)
    (he : ∀ n, information A₀ φ n *ᵥ e n = A₀ *ᵥ e₀ + z n)
    (hf : ∀ n, information 1 φ n *ᵥ f n = z n-truth)
    (B : ℝ) (hφ : ∀ n, coordinateSquare (φ n) ≤ B)
    (g : ℕ → ℝ) (hg : ∀ n, 1 ≤ g n) (hgm : Monotone g)
    (hfloss : (fun N => ∑ j ∈ Finset.range N, (φ j ⬝ᵥ f j)^2) =O[atTop] g)
    (hfenergy : (fun n => energy (information 1 φ n) (f n)) =O[atTop] g) :
    (fun N => ∑ j ∈ Finset.range N, (φ j ⬝ᵥ e j)^2) =O[atTop] g := by
  obtain ⟨D,hD,hef⟩ := isBigO_global_bound _ g hg hfenergy
  let C : Mat d := 1-A₀
  let v : Vec d := A₀*ᵥe₀+truth
  let a : ℝ := matrixAbsSum (Cᵀ*C)
  let K : ℝ := 2*(coordinateSquare v+a*D)
  let u : ℕ → Vec d := fun n => v+C*ᵥf n
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hv : 0 ≤ coordinateSquare v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK : 0 ≤ K := by dsimp [K];positivity
  have hu (n : ℕ) : coordinateSquare (u n) ≤ K*g n := by
    have hfn : coordinateSquare (f n) ≤ D*g n := (identity_information_lower φ n (f n)).trans
      ((le_abs_self _).trans (hef n))
    have hC := coordinate_square_matrix_bound C (f n)
    have hsum := coordinate_square_add_bound v (C*ᵥf n)
    have hDg := mul_le_mul_of_nonneg_left hfn ha
    change coordinateSquare (u n) ≤ _ at hsum
    dsimp [u,K,a] at *
    nlinarith [hg n]
  have hp := inverse_perturbation_rate A₀ φ u hA B K hK g
    (fun n => zero_le_one.trans (hg n)) hgm hφ hu
  have hsum : (fun N => ∑ j ∈ Finset.range N, (φ j ⬝ᵥ e j)^2) =O[atTop]
      (fun N => (∑ j ∈ Finset.range N, (φ j ⬝ᵥ f j)^2)+
        ∑ j ∈ Finset.range N, (φ j ⬝ᵥ ((information A₀ φ j)⁻¹ *ᵥ u j))^2) := by
    apply IsBigO.of_bound 2
    apply Eventually.of_forall
    intro N
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.norm_of_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    calc
      _ = ∑ j ∈ Finset.range N, ((φ j ⬝ᵥ f j)+
          (φ j ⬝ᵥ ((information A₀ φ j)⁻¹ *ᵥ u j)))^2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [prior_difference_normal A₀ φ e f z e₀ truth hA he hf j,dotProduct_add]
      _ ≤ _ := by simpa only [mul_add] using square_sum_perturbation _ _ N
  exact hsum.trans (hfloss.add hp)

theorem log_energy_one {d : ℕ} (φ : ℕ → Vec d) (n : ℕ) :
    1 ≤ Real.log (Real.exp 1+regressorEnergy φ n) := by
  have hr : 0 ≤ regressorEnergy φ n := add_nonneg zero_le_one
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h := Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hr)
  simpa only [Real.log_exp] using h

theorem log_energy_monotone {d : ℕ} (φ : ℕ → Vec d) :
    Monotone (fun n => Real.log (Real.exp 1+regressorEnergy φ n)) := by
  intro n m hnm
  apply Real.log_le_log
  · have hr : 0 ≤ regressorEnergy φ n := add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith [Real.exp_pos 1]
  · exact add_le_add_left (regressor_energy_monotone φ hnm) _

theorem bounded_weighted_loss_transfer {d : ℕ} (A₀ : Mat d) (φ : ℕ → Vec d)
    (ε g : ℕ → ℝ) (hA : A₀.PosDef) (B : ℝ)
    (hφ : ∀ n, coordinateSquare (φ n) ≤ B)
    (hweighted : (fun N => ∑ j ∈ Finset.range N, ε j^2 /
      (1+leverage (information A₀ φ j) (φ j))) =O[atTop] g) :
    (fun N => ∑ j ∈ Finset.range N, ε j^2) =O[atTop] g := by
  have hdom : (fun N => ∑ j ∈ Finset.range N, ε j^2) =O[atTop]
      (fun N => ∑ j ∈ Finset.range N, ε j^2 /
        (1+leverage (information A₀ φ j) (φ j))) := by
    apply IsBigO.of_bound (1+matrixAbsSum A₀⁻¹*B)
    apply Eventually.of_forall
    intro N
    have hn (j : ℕ) : 0 ≤ ε j^2 / (1+leverage (information A₀ φ j) (φ j)) :=
      div_nonneg (sq_nonneg _) (denominator_positive _ _ (information_positive_all A₀ φ hA j)).le
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => hn j)]
    exact rls_prefix_loss_bound A₀ φ ε hA N B (fun j _ => hφ j)
  exact hdom.trans hweighted

theorem closed_prediction_loss_from_fixed_prior (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : ClosedState p q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ) (B : ℝ)
    (hφ : ∀ n, coordinateSquare (closedTrajectory p q truth s₀ r w n) ≤ B)
    (fixedGuoLoss :
      let φ := closedTrajectory p q truth s₀ r w
      let f := fun n => estimates 1 φ (fun j => φ j ⬝ᵥ truth+w j) 0 n-truth
      (fun N => ∑ j ∈ Finset.range N, (φ j ⬝ᵥ f j)^2 /
        (1+leverage (information 1 φ j) (φ j))) =O[atTop]
        (fun N => Real.log (Real.exp 1+regressorEnergy φ N)))
    (fixedGuoEnergy :
      let φ := closedTrajectory p q truth s₀ r w
      let f := fun n => estimates 1 φ (fun j => φ j ⬝ᵥ truth+w j) 0 n-truth
      (fun n => energy (information 1 φ n) (f n)) =O[atTop]
        (fun N => Real.log (Real.exp 1+regressorEnergy φ N))) :
    (fun N => ∑ j ∈ Finset.range N,
      (closedTrajectory p q truth s₀ r w j ⬝ᵥ
        ((closedRun p q truth s₀ r w j).1.1-truth))^2) =O[atTop]
      (fun N => Real.log (Real.exp 1+regressorEnergy (closedTrajectory p q truth s₀ r w) N)) := by
  let φ := closedTrajectory p q truth s₀ r w
  let e := fun n => (closedRun p q truth s₀ r w n).1.1-truth
  let f := fun n => estimates (1 : Mat (p+(q+1))) φ (fun j => φ j ⬝ᵥ truth+w j) 0 n-truth
  let z := fun n => ∑ j ∈ Finset.range n, w j • φ j
  have he (n : ℕ) : information s₀.1.2 φ n *ᵥ e n = s₀.1.2*ᵥ(s₀.1.1-truth)+z n := by
    have h := closed_normal_equation p q truth s₀ hS r w n
    rw [closed_information] at h
    exact h
  have hf (n : ℕ) : information 1 φ n *ᵥ f n = z n-truth := by
    have h := normal_equation (1 : Mat (p+(q+1))) φ w 0 truth Matrix.PosDef.one n
    simpa only [one_mulVec,zero_sub,neg_add_eq_sub] using h
  exact initial_prior_transfer s₀.1.2 φ e f z (s₀.1.1-truth) truth hS he hf B hφ _
    (log_energy_one φ) (log_energy_monotone φ)
    (bounded_weighted_loss_transfer 1 φ (fun j => φ j ⬝ᵥ f j) _ Matrix.PosDef.one B hφ fixedGuoLoss)
    fixedGuoEnergy

theorem nat_successor_bigO (f g : ℕ → ℝ)
    (h : (fun n => f (n+1)) =O[atTop] (fun n => g (n+1))) : f =O[atTop] g := by
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hb.bound
  apply IsBigO.of_bound C
  apply eventually_atTop.mpr
  refine ⟨n₀+1,fun n hn => ?_⟩
  have hn0 : n₀ ≤ n-1 := by omega
  simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hn₀ (n-1) hn0

theorem raw_log_energy_bound {d : ℕ} (φ : ℕ → Vec d) :
    (fun n => Real.log (regressorEnergy φ (n+1))) =O[atTop]
      (fun n => Real.log (Real.exp 1+regressorEnergy φ (n+1))) := by
  apply isBigO_of_le
  intro n
  have hr : 1 ≤ regressorEnergy φ (n+1) := by
    dsimp [regressorEnergy]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Real.norm_of_nonneg (Real.log_nonneg hr),
    Real.norm_of_nonneg (zero_le_one.trans (log_energy_one φ (n+1)))]
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one hr) (by linarith [Real.exp_pos 1])

theorem corollary31_prefix_normalization {d : ℕ} (φ : ℕ → Vec d) (a E : ℕ → ℝ)
    (hweighted : (fun n => ∑ j ∈ Finset.range n, a (j+1)) =O[atTop]
      (fun n => Real.log (regressorEnergy φ (n+1))))
    (henergy : (fun n => E (n+1)) =O[atTop]
      (fun n => Real.log (regressorEnergy φ (n+1)))) :
    ((fun n => ∑ j ∈ Finset.range n, a j) =O[atTop]
      (fun n => Real.log (Real.exp 1+regressorEnergy φ n))) ∧
    (E =O[atTop] (fun n => Real.log (Real.exp 1+regressorEnergy φ n))) := by
  have hc : (fun _ : ℕ => a 0) =O[atTop]
      (fun n => Real.log (Real.exp 1+regressorEnergy φ (n+1))) := by
    apply IsBigO.of_bound |a 0|
    apply Eventually.of_forall
    intro n
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (zero_le_one.trans (log_energy_one φ (n+1)))]
    nlinarith [abs_nonneg (a 0),log_energy_one φ (n+1)]
  have hw := (hweighted.trans (raw_log_energy_bound φ)).add hc
  have hw' : (fun n => ∑ j ∈ Finset.range (n+1), a j) =O[atTop]
      (fun n => Real.log (Real.exp 1+regressorEnergy φ (n+1))) := by
    simpa only [Finset.sum_range_succ'] using hw
  exact ⟨nat_successor_bigO _ _ hw',nat_successor_bigO _ _ (henergy.trans (raw_log_energy_bound φ))⟩

noncomputable def Guo95FixedPrior : Prop :=
  ∀ (d : ℕ) (Ω : Type u) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (φ : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (truth : Vec d) (s Ks σ₂ : ℝ),
    0 < d → 2 < s → 0 < σ₂ →
    (∀ n, Measurable[F n] (φ n)) → (∀ n, Measurable[F (n+1)] (w n)) →
    (∀ n, Integrable (w n) μ) → (∀ n, Integrable (fun ω => w n ω^2) μ) →
    (∀ n, Integrable (fun ω => |w n ω|^s) μ) →
    (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
    (∀ n, μ[(fun ω => w n ω^2) | F n] =ᵐ[μ] fun _ => σ₂) →
    (∀ n, μ[(fun ω => |w n ω|^s) | F n] ≤ᵐ[μ] fun _ => Ks) →
    ∀ᵐ ω ∂μ,
      let v := fun n => φ n ω
      let e := fun n => estimates (1 : Mat d) v (fun j => v j ⬝ᵥtruth+w j ω) 0 n-truth
      ((fun n => ∑ j ∈ Finset.range n, (v (j+1) ⬝ᵥe (j+1))^2 /
        (1+leverage (information 1 v (j+1)) (v (j+1)))) =O[atTop]
        (fun n => Real.log (regressorEnergy v (n+1)))) ∧
      ((fun n => energy (information 1 v (n+1)) (e (n+1))) =O[atTop]
        (fun n => Real.log (regressorEnergy v (n+1))))

-- Regularized full-prefix consequence used by the manuscript, including zero regressors.
noncomputable def GuoRegularizedFixedPrior : Prop :=
  ∀ (d : ℕ) (Ω : Type u) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (φ : ℕ → Ω → Vec d) (w : ℕ → Ω → ℝ)
    (truth : Vec d) (s Ks σ₂ : ℝ),
    0 < d → 2 < s → 0 < σ₂ →
    (∀ n, Measurable[F n] (φ n)) → (∀ n, Measurable[F (n+1)] (w n)) →
    (∀ n, Integrable (w n) μ) → (∀ n, Integrable (fun ω => w n ω^2) μ) →
    (∀ n, Integrable (fun ω => |w n ω|^s) μ) →
    (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
    (∀ n, μ[(fun ω => w n ω^2) | F n] =ᵐ[μ] fun _ => σ₂) →
    (∀ n, μ[(fun ω => |w n ω|^s) | F n] ≤ᵐ[μ] fun _ => Ks) →
    ∀ᵐ ω ∂μ,
      let v := fun n => φ n ω
      let e := fun n => estimates (1 : Mat d) v (fun j => v j ⬝ᵥtruth+w j ω) 0 n-truth
      ((fun n => ∑ j ∈ Finset.range n, (v j ⬝ᵥe j)^2 /
        (1+leverage (information 1 v j) (v j))) =O[atTop]
        (fun n => Real.log (Real.exp 1+regressorEnergy v n))) ∧
      ((fun n => energy (information 1 v n) (e n)) =O[atTop]
        (fun n => Real.log (Real.exp 1+regressorEnergy v n)))

theorem fir_nonexit_prediction_rates {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (D : FirFilterData b hB) (δ M Y : ℝ) (hδ : δ ≤ D.radius) (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (truth : Vec (0+(q+1))) (s₀ : ClosedState 0 q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (hr : ∀ n, |r n| ≤ Y) (hhistory : ∀ i : Fin q, |s₀.2.2 i| ≤ M)
    (hθ : ∀ n, ‖WithLp.toLp 2 (firActualParameter q (closedRun 0 q truth s₀ r w n)-b)‖ ≤ δ)
    (guoPredictionLoss : (fun n => ∑ j ∈ Finset.range n,
      (closedTrajectory 0 q truth s₀ r w j ⬝ᵥ
        ((closedRun 0 q truth s₀ r w j).1.1-truth)) ^ 2 /
        (1 + leverage (closedRun 0 q truth s₀ r w j).1.2
          (closedTrajectory 0 q truth s₀ r w j))) =O[atTop]
      (fun n => Real.log (Real.exp 1 + regressorEnergy (closedTrajectory 0 q truth s₀ r w) n))) :
    regressorEnergy (closedTrajectory 0 q truth s₀ r w) =O[atTop] (fun n => (n : ℝ)) ∧
      (∃ K : ℝ, ∀ n, leverage (closedRun 0 q truth s₀ r w n).1.2
        (closedTrajectory 0 q truth s₀ r w n) ≤ K) ∧
      (fun n => ∑ j ∈ Finset.range n, closedResidual 0 q truth s₀ r w j ^ 2) =O[atTop]
        (fun n : ℕ => Real.log n) := by
  have hg (n : ℕ) : closedGain 0 q (closedRun 0 q truth s₀ r w n) ≠ 0 :=
    (D.neighborhood _ ((hθ n).trans hδ)).1
  apply fir_nonexit_rates_from_guo b hB D δ M Y hδ hM hY truth s₀ hS r w hr hhistory hθ
  simpa only [closed_residual_prediction_square 0 q truth s₀ r w _ (hg _)] using guoPredictionLoss

theorem fir_nonexit_from_accepted_guo {q : ℕ} (guo : GuoRegularizedFixedPrior.{u})
    (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (D : FirFilterData b hB) (δ M Y s Ks σ₂ : ℝ)
    (hδ : δ ≤ D.radius) (hM : 0 ≤ M) (hY : 0 ≤ Y) (hs : 2 < s) (hσ : 0 < σ₂)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState 0 q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ)
    (hr : ∀ n, Measurable[F 0] (r n)) (hw : ∀ n, Measurable[F (n+1)] (w n))
    (hS : ∀ ω, (s₀ ω).1.2.PosDef) (hrb : ∀ n ω, |r n ω| ≤ Y)
    (hhistory : ∀ ω (i : Fin q), |(s₀ ω).2.2 i| ≤ M)
    (hmean : ∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0)
    (hvar : ∀ n, μ[(fun ω => w n ω^2) | F n] =ᵐ[μ] fun _ => σ₂)
    (hhigh : ∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w n ω|^s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Ks) :
    let truth := Fin.append (fun i : Fin 0 => Fin.elim0 i) b
    let run := fun n ω => closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
    let φ := fun ω => closedTrajectory 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω)
    let ε := fun ω => closedResidual 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω)
    ∀ᵐ ω ∂μ, (∀ n, ‖WithLp.toLp 2 (firActualParameter q (run n ω)-b)‖ ≤ δ) →
      regressorEnergy (φ ω) =O[atTop] (fun n => (n : ℝ)) ∧
      (∃ K : ℝ, ∀ n, leverage (run n ω).1.2 (φ ω n) ≤ K) ∧
      (fun n => ∑ j ∈ Finset.range n, ε ω j ^ 2) =O[atTop]
        (fun n : ℕ => Real.log n) := by
  intro truth run φ ε
  let Φ : ℕ → Ω → Vec (0+(q+1)) := fun n ω => φ ω n
  have hΦ (n : ℕ) : Measurable[F n] (Φ n) := by
    have hsrun := closed_run_initial_adapted F 0 q truth s₀ hs₀ r w hr hw n
    exact @measurable_closed_phi Ω (F n) 0 q _ (r n) hsrun
      ((hr n).mono (F.mono (Nat.zero_le n)) le_rfl)
  have hwm (n : ℕ) : Measurable (w n) := (hw n).mono (F.le (n+1)) le_rfl
  have hLp (n : ℕ) : MemLp (w n) (ENNReal.ofReal s) μ :=
    memLp_of_positive_power_bound (F n) μ (F.le n) (w n) (hwm n) s Ks (by linarith) (hhigh n)
  have hwi (n : ℕ) : Integrable (w n) μ := (hLp n).integrable (by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ s by linarith))
  have hw₂ (n : ℕ) : Integrable (fun ω => w n ω^2) μ := by
    have hp : MemLp (w n) 2 μ := (hLp n).mono_exponent (by
      simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hs.le)
    simpa only [Real.norm_eq_abs,sq_abs] using hp.integrable_norm_pow (by decide : (2:ℕ)≠0)
  have hws (n : ℕ) : Integrable (fun ω => |w n ω|^s) μ :=
    positive_moment_integrable_bound (F n) (F.le n) _
      ((continuous_abs.measurable.comp (hwm n)).pow_const s)
      (fun ω => Real.rpow_nonneg (abs_nonneg _) _) Ks (hhigh n)
  have hmom (n : ℕ) : μ[(fun ω => |w n ω|^s) | F n] ≤ᵐ[μ] fun _ => max Ks 0 :=
    positive_moment_real_bound (F n) (F.le n) _ _
      ((continuous_abs.measurable.comp (hwm n)).pow_const s)
      (fun ω => Real.rpow_nonneg (abs_nonneg _) _) (hws n) (fun _ => le_max_right Ks 0)
      ((hhigh n).trans (Eventually.of_forall fun _ => ENNReal.ofReal_le_ofReal (le_max_left Ks 0)))
  have hg := guo (0+(q+1)) Ω μ F Φ w truth s (max Ks 0) σ₂ (by omega) hs hσ
    hΦ hw hwi hw₂ hws hmean hvar hmom
  filter_upwards [hg] with ω hguo hnoexit
  let v := φ ω
  have hloss := hguo.1
  have henergy := hguo.2
  obtain ⟨B,hB0,hvb⟩ := fir_nonexit_regressor_bound b hB D δ M Y hδ hM hY truth
    (s₀ ω) (fun j => r j ω) (fun j => w j ω) (fun n => hrb n ω) (hhistory ω) hnoexit
  have hpred := closed_prediction_loss_from_fixed_prior 0 q truth (s₀ ω) (hS ω)
    (fun j => r j ω) (fun j => w j ω) B hvb hloss henergy
  have hlinear := (bounded_regressor_rates v B hB0 hvb).1
  have hfinite : ∃ K : ℝ, ∀ n, leverage (run n ω).1.2 (v n) ≤ K := by
    refine ⟨matrixAbsSum (s₀ ω).1.2⁻¹*B,fun n => ?_⟩
    rw [closed_information]
    apply (rls_leverage_coordinate_bound _ v (hS ω) n).trans
    exact mul_le_mul_of_nonneg_left (hvb n)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hgain (n : ℕ) : closedGain 0 q (run n ω) ≠ 0 :=
    (D.neighborhood _ ((hnoexit n).trans hδ)).1
  have hresid : (fun N => ∑ j ∈ Finset.range N, ε ω j^2) =O[atTop]
      (fun N => Real.log (Real.exp 1+regressorEnergy v N)) := by
    have hsq (j : ℕ) : ε ω j^2 = (v j ⬝ᵥ ((run j ω).1.1-truth))^2 :=
      closed_residual_prediction_square 0 q truth (s₀ ω)
        (fun j => r j ω) (fun j => w j ω) j (hgain j)
    simpa only [hsq] using hpred
  have hr0 : ∀ᶠ N in atTop, 0 ≤ regressorEnergy v N := Eventually.of_forall fun _ =>
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨hlinear,hfinite,hresid.trans (log_of_linear_energy (regressorEnergy v) atTop
    (Real.exp 1) (Real.one_le_exp (by norm_num)) hr0 hlinear tendsto_natCast_atTop_atTop)⟩

noncomputable def FirAcceptedPost {q : ℕ} (b : Vec (q+1)) (δ M Y s Ks : ℝ) : Prop :=
  ∀ σ₂ : ℝ, 0 < σ₂ →
    ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℕ mΩ) (s₀ : Ω → ClosedState 0 q), Measurable[F 0] s₀ →
    ∀ (r w : ℕ → Ω → ℝ),
    (∀ n, Measurable[F 0] (r n)) → (∀ n, Measurable[F (n+1)] (w n)) →
    (∀ ω, (s₀ ω).1.2.PosDef) → (∀ n ω, |r n ω| ≤ Y) →
    (∀ ω (i : Fin q), |(s₀ ω).2.2 i| ≤ M) →
    (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
    (∀ n, μ[(fun ω => w n ω^2) | F n] =ᵐ[μ] fun _ => σ₂) →
    (∀ n, positiveConditionalMoment (F n) μ
      (fun ω => ENNReal.ofReal (|w n ω|^s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Ks) →
    let truth := Fin.append (fun i : Fin 0 => Fin.elim0 i) b
    let run := fun n ω => closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
    let φ := fun ω => closedTrajectory 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω)
    let ε := fun ω => closedResidual 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω)
    ∀ᵐ ω ∂μ, (∀ n, ‖WithLp.toLp 2 (firActualParameter q (run n ω)-b)‖ ≤ δ) →
      regressorEnergy (φ ω) =O[atTop] (fun n => (n : ℝ)) ∧
      (∃ K : ℝ, ∀ n, leverage (run n ω).1.2 (φ ω n) ≤ K) ∧
      (fun n => ∑ j ∈ Finset.range n, ε ω j ^ 2) =O[atTop]
        (fun n : ℕ => Real.log n)

theorem fir_bounded_with_accepted_guo {q : ℕ} (guo : GuoRegularizedFixedPrior.{u})
    (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M Y s Ks : ℝ, 0 ≤ M → 0 ≤ Y →
      2 < s → s < 3 → 0 ≤ Ks →
      ∃ C L₀ : ℝ, 0 ≤ C ∧ 0 < L₀ ∧
        FirNonexitStatement.{u} b δ M Y s Ks C L₀ ∧ FirAcceptedPost.{u} b δ M Y s Ks := by
  obtain ⟨D⟩ := fir_filters b hB
  obtain ⟨δ,hδ,hδD,hprob⟩ := fir_nonexit_probability_with_radius.{u} b hB D
  refine ⟨δ,hδ,?_⟩
  intro M Y s Ks hM hY hs hs3 hKs
  obtain ⟨C,L₀,hC,hL₀,hprob⟩ := hprob M Y s Ks hM hY hs hs3 hKs
  refine ⟨C,L₀,hC,hL₀,hprob,?_⟩
  intro σ₂ hσ Ω mΩ μ inst F s₀ hs₀ r w hr hw hS hrb hhistory hmean hvar hhigh
  exact fir_nonexit_from_accepted_guo guo b hB D δ M Y s Ks σ₂ hδD hM hY hs hσ
    μ F s₀ hs₀ r w hr hw hS hrb hhistory hmean hvar hhigh

end Paper002.Moment.FirStoppedScore
