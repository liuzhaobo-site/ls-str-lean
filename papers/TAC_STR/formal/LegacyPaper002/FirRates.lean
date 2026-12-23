import LegacyPaper002.FirNonexit
import LegacyPaper002.LocalPerformance

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ENNReal ProbabilityTheory Topology MatrixOrder
namespace Paper002.Moment.FirStoppedScore
universe u

theorem bounded_regressor_log_loss {d : ℕ} (A₀ : Mat d) (φ : ℕ → Vec d)
    (ε : ℕ → ℝ) (hA : A₀.PosDef) (B : ℝ) (hB : 0 ≤ B)
    (hφ : ∀ n, coordinateSquare (φ n) ≤ B)
    (hguo : (fun n => ∑ j ∈ Finset.range n,
      ε j ^ 2 / (1 + leverage (information A₀ φ j) (φ j))) =O[atTop]
      (fun n => Real.log (Real.exp 1 + regressorEnergy φ n))) :
    regressorEnergy φ =O[atTop] (fun n => (n : ℝ)) ∧
      (∃ K : ℝ, ∀ n, leverage (information A₀ φ n) (φ n) ≤ K) ∧
      (fun n => ∑ j ∈ Finset.range n, ε j ^ 2) =O[atTop]
        (fun n : ℕ => Real.log n) := by
  have hlinear := (bounded_regressor_rates φ B hB hφ).1
  have hC : 0 ≤ matrixAbsSum A₀⁻¹ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hh (n : ℕ) : leverage (information A₀ φ n) (φ n) ≤ matrixAbsSum A₀⁻¹ * B :=
    (rls_leverage_coordinate_bound A₀ φ hA n).trans (mul_le_mul_of_nonneg_left (hφ n) hC)
  refine ⟨hlinear, ⟨_, hh⟩, ?_⟩
  have hprefix : (fun n => ∑ j ∈ Finset.range n, ε j ^ 2) =O[atTop]
      (fun n => ∑ j ∈ Finset.range n, ε j ^ 2 /
        (1 + leverage (information A₀ φ j) (φ j))) := by
    apply IsBigO.of_bound (1 + matrixAbsSum A₀⁻¹ * B)
    apply Eventually.of_forall
    intro n
    have hden (j : ℕ) : 0 ≤ 1 + leverage (information A₀ φ j) (φ j) :=
      add_nonneg zero_le_one (leverage_nonnegative _ _ (information_positive_all A₀ φ hA j))
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _)
        (hden j))]
    exact rls_prefix_loss_bound A₀ φ ε hA n B (fun j _ => hφ j)
  have hr0 : ∀ᶠ n in atTop, 0 ≤ regressorEnergy φ n := Eventually.of_forall fun _ =>
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact (hprefix.trans hguo).trans (log_of_linear_energy (regressorEnergy φ) atTop
    (Real.exp 1) (Real.one_le_exp (by norm_num)) hr0 hlinear tendsto_natCast_atTop_atTop)

theorem fir_closed_coordinate_square (q : ℕ) (s : ClosedState 0 q) (r : ℝ) :
    coordinateSquare (closedPhi 0 q s r) = coordinateSquare (firActualRegressor q s r) := by
  simp only [coordinateSquare, Fin.sum_univ_add, Fin.sum_univ_zero, zero_add,
    firActualRegressor]

theorem fir_nonexit_regressor_bound {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (D : FirFilterData b hB) (δ M Y : ℝ) (hδ : δ ≤ D.radius) (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (truth : Vec (0+(q+1))) (s₀ : ClosedState 0 q) (r w : ℕ → ℝ)
    (hr : ∀ n, |r n| ≤ Y) (hhistory : ∀ i : Fin q, |s₀.2.2 i| ≤ M)
    (hθ : ∀ n, ‖WithLp.toLp 2 (firActualParameter q (closedRun 0 q truth s₀ r w n)-b)‖ ≤ δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, coordinateSquare (closedTrajectory 0 q truth s₀ r w n) ≤ B := by
  let B := (2*D.normC*q)*M +
    (2*D.inverseC*companionNorm b hB (Pi.single 0 1)/(1-D.contraction))*Y
  have hnormC : 0 ≤ D.normC := by linarith [D.normC_gt_one]
  have hfirst : 0 ≤ (2*D.normC*q) := by positivity
  have hB0 : 0 ≤ B := by
    dsimp [B]
    have hnorm : 0 ≤ companionNorm b hB (Pi.single 0 1) :=
      (norm_nonneg _).trans (D.norm_lower _)
    have hinverse := D.inverseC_nonneg
    have hden : 0 < 1-D.contraction := sub_pos.mpr D.contraction_lt_one
    positivity
  refine ⟨B^2, sq_nonneg B, fun n => ?_⟩
  have hb := D.input truth s₀ r w M Y hM hY hr hhistory n
    (fun j _ => (hθ j).trans hδ)
  have hp : D.contraction^n ≤ 1 := pow_le_one₀ D.contraction_pos.le D.contraction_lt_one.le
  have hn : ‖WithLp.toLp 2 (firActualRegressor q (closedRun 0 q truth s₀ r w n) (r n))‖ ≤ B := by
    have hdec := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hfirst) hM
    dsimp [B]
    nlinarith [abs_nonneg (closedInput 0 q (closedRun 0 q truth s₀ r w n) (r n))]
  rw [closedTrajectory, fir_closed_coordinate_square, coordinate_square_euclidean]
  exact pow_le_pow_left₀ (norm_nonneg _) hn 2

theorem fir_nonexit_rates_from_guo {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0)
    (D : FirFilterData b hB) (δ M Y : ℝ) (hδ : δ ≤ D.radius) (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (truth : Vec (0+(q+1))) (s₀ : ClosedState 0 q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (hr : ∀ n, |r n| ≤ Y) (hhistory : ∀ i : Fin q, |s₀.2.2 i| ≤ M)
    (hθ : ∀ n, ‖WithLp.toLp 2 (firActualParameter q (closedRun 0 q truth s₀ r w n)-b)‖ ≤ δ)
    (guoWeightedLoss : (fun n => ∑ j ∈ Finset.range n,
      closedResidual 0 q truth s₀ r w j ^ 2 /
        (1 + leverage (closedRun 0 q truth s₀ r w j).1.2
          (closedTrajectory 0 q truth s₀ r w j))) =O[atTop]
      (fun n => Real.log (Real.exp 1 + regressorEnergy (closedTrajectory 0 q truth s₀ r w) n))) :
    regressorEnergy (closedTrajectory 0 q truth s₀ r w) =O[atTop] (fun n => (n : ℝ)) ∧
      (∃ K : ℝ, ∀ n, leverage (closedRun 0 q truth s₀ r w n).1.2
        (closedTrajectory 0 q truth s₀ r w n) ≤ K) ∧
      (fun n => ∑ j ∈ Finset.range n, closedResidual 0 q truth s₀ r w j ^ 2) =O[atTop]
        (fun n : ℕ => Real.log n) := by
  obtain ⟨B, hB0, hφ⟩ := fir_nonexit_regressor_bound b hB D δ M Y hδ hM hY truth s₀ r w hr hhistory hθ
  simp_rw [closed_information] at guoWeightedLoss ⊢
  exact bounded_regressor_log_loss s₀.1.2 (closedTrajectory 0 q truth s₀ r w)
    (closedResidual 0 q truth s₀ r w) hS B hB0 hφ guoWeightedLoss

noncomputable def FirPostNonexitStatement {q : ℕ} (b : Vec (q+1)) (δ M Y : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
    (s₀ : Ω → ClosedState 0 q) (r w : ℕ → Ω → ℝ),
    (∀ ω, (s₀ ω).1.2.PosDef) →
    (∀ n ω, |r n ω| ≤ Y) → (∀ ω (i : Fin q), |(s₀ ω).2.2 i| ≤ M) →
    let truth := Fin.append (fun i : Fin 0 => Fin.elim0 i) b
    let run := fun n ω => closedRun 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
    let φ := fun ω => closedTrajectory 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω)
    let ε := fun ω => closedResidual 0 q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω)
    (∀ᵐ ω ∂μ, (fun n => ∑ j ∈ Finset.range n, ε ω j ^ 2 /
      (1 + leverage (run j ω).1.2 (φ ω j))) =O[atTop]
      (fun n => Real.log (Real.exp 1 + regressorEnergy (φ ω) n))) →
    ∀ᵐ ω ∂μ, (∀ n, ‖WithLp.toLp 2 (firActualParameter q (run n ω)-b)‖ ≤ δ) →
      regressorEnergy (φ ω) =O[atTop] (fun n => (n : ℝ)) ∧
      (∃ K : ℝ, ∀ n, leverage (run n ω).1.2 (φ ω n) ≤ K) ∧
      (fun n => ∑ j ∈ Finset.range n, ε ω j ^ 2) =O[atTop]
        (fun n : ℕ => Real.log n)

theorem fir_bounded_from_guo {q : ℕ} (b : Vec (q+1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M Y s Ks : ℝ, 0 ≤ M → 0 ≤ Y →
      2 < s → s < 3 → 0 ≤ Ks →
      ∃ C L₀ : ℝ, 0 ≤ C ∧ 0 < L₀ ∧
        FirNonexitStatement.{u} b δ M Y s Ks C L₀ ∧ FirPostNonexitStatement.{u} b δ M Y := by
  obtain ⟨D⟩ := fir_filters b hB
  obtain ⟨δ, hδ, hδD, hprob⟩ := fir_nonexit_probability_with_radius.{u} b hB D
  refine ⟨δ, hδ, ?_⟩
  intro M Y s Ks hM hY hs hs3 hKs
  obtain ⟨C, L₀, hC, hL₀, hprob⟩ := hprob M Y s Ks hM hY hs hs3 hKs
  refine ⟨C, L₀, hC, hL₀, hprob, ?_⟩
  intro Ω mΩ μ s₀ r w hS hr hhistory truth run φ ε hguo
  filter_upwards [hguo] with ω hg hnoexit
  exact fir_nonexit_rates_from_guo b hB D δ M Y hδD hM hY truth (s₀ ω) (hS ω)
    (fun j => r j ω) (fun j => w j ω) (fun n => hr n ω) (hhistory ω) hnoexit hg

end Paper002.Moment.FirStoppedScore
