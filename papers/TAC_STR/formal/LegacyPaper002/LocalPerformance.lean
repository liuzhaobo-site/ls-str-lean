import LegacyPaper002.StoppedLoop

set_option autoImplicit false

namespace Paper002

open Matrix MeasureTheory ProbabilityTheory Filter Asymptotics

theorem closed_loss_from_guo (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (hlinear : regressorEnergy (closedTrajectory p q truth s₀ r w) =O[atTop]
      (fun n => (n : ℝ)))
    (hmax : prefixSquareMax (closedTrajectory p q truth s₀ r w) =O[atTop]
      (fun n => (n : ℝ) ^ γ))
    (hguo : (fun n => ∑ j ∈ Finset.range n,
      closedResidual p q truth s₀ r w j ^ 2 /
        (1 + leverage (closedRun p q truth s₀ r w j).1.2
          (closedTrajectory p q truth s₀ r w j))) =O[atTop]
      (fun n => Real.log (Real.exp 1 + regressorEnergy (closedTrajectory p q truth s₀ r w) n))) :
    (fun n => ∑ j ∈ Finset.range n, closedResidual p q truth s₀ r w j ^ 2)
      =o[atTop] (fun n => (n : ℝ)) := by
  have hnonneg (n : ℕ) : 0 ≤ regressorEnergy (closedTrajectory p q truth s₀ r w) n :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hlog := log_of_linear_energy (regressorEnergy (closedTrajectory p q truth s₀ r w))
    atTop (Real.exp 1) (Real.one_le_exp (by norm_num))
    (Eventually.of_forall hnonneg) hlinear tendsto_natCast_atTop_atTop
  have hw := hguo.trans hlog
  simp_rw [closed_information] at hw
  simpa only [Real.rpow_one] using
    rls_loss_rate s₀.1.2 (closedTrajectory p q truth s₀ r w)
      (closedResidual p q truth s₀ r w) hS atTop γ 1 hγ hγ1
      tendsto_natCast_atTop_atTop hmax hw

theorem bounded_regressor_rates {d : ℕ} (φ : ℕ → Vec d) (B : ℝ)
    (hB : 0 ≤ B) (hφ : ∀ n, coordinateSquare (φ n) ≤ B) :
    regressorEnergy φ =O[atTop] (fun n => (n : ℝ)) ∧
      prefixSquareMax φ =O[atTop] (fun n => (n : ℝ) ^ (0 : ℝ)) := by
  constructor
  · apply isBigO_iff.mpr
    refine ⟨1 + B, eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have hs : (∑ j ∈ Finset.range n, coordinateSquare (φ j)) ≤ n * B := by
      calc
        _ ≤ ∑ _j ∈ Finset.range n, B := Finset.sum_le_sum fun j _ => hφ j
        _ = n * B := by simp
    have hp : 0 ≤ regressorEnergy φ n := add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    change 1 + (∑ j ∈ Finset.range n, coordinateSquare (φ j)) ≤ _
    nlinarith
  · apply isBigO_iff.mpr
    refine ⟨B, Eventually.of_forall fun n => ?_⟩
    rw [Real.norm_of_nonneg (prefix_max_nonnegative φ n), Real.rpow_zero, norm_one, mul_one]
    exact (prefix_max_le_iff φ n B).mpr ⟨hB, fun j _ => hφ j⟩

theorem closed_bounded_loss_from_guo (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (hS : s₀.1.2.PosDef) (r w : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hφ : ∀ n, coordinateSquare (closedTrajectory p q truth s₀ r w n) ≤ B)
    (hguo : (fun n => ∑ j ∈ Finset.range n,
      closedResidual p q truth s₀ r w j ^ 2 /
        (1 + leverage (closedRun p q truth s₀ r w j).1.2
          (closedTrajectory p q truth s₀ r w j))) =O[atTop]
      (fun n => Real.log (Real.exp 1 + regressorEnergy (closedTrajectory p q truth s₀ r w) n))) :
    regressorEnergy (closedTrajectory p q truth s₀ r w) =O[atTop] (fun n => (n : ℝ)) ∧
      (fun n => ∑ j ∈ Finset.range n, closedResidual p q truth s₀ r w j ^ 2)
        =o[atTop] (fun n => (n : ℝ)) := by
  obtain ⟨hl, hm⟩ := bounded_regressor_rates (closedTrajectory p q truth s₀ r w) B hB hφ
  exact ⟨hl, closed_loss_from_guo p q truth s₀ hS r w 0 (by norm_num) (by norm_num)
    hl hm hguo⟩

theorem closed_performance_on_capture {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p q : ℕ) (truth : Vec (p + (q + 1)))
    (s₀ : ClosedState p q) (hS : s₀.1.2.PosDef) (r w : ℕ → Ω → ℝ) (C : Set Ω)
    (hguo : ∀ᵐ ω ∂μ, (fun n => ∑ j ∈ Finset.range n,
      closedResidual p q truth s₀ (fun k => r k ω) (fun k => w k ω) j ^ 2 /
        (1 + leverage (closedRun p q truth s₀ (fun k => r k ω) (fun k => w k ω) j).1.2
          (closedTrajectory p q truth s₀ (fun k => r k ω) (fun k => w k ω) j))) =O[atTop]
      (fun n => Real.log (Real.exp 1 + regressorEnergy
        (closedTrajectory p q truth s₀ (fun k => r k ω) (fun k => w k ω)) n)))
    (hlocal : ∀ᵐ ω ∂μ, ω ∈ C → ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      regressorEnergy (closedTrajectory p q truth s₀ (fun k => r k ω) (fun k => w k ω))
        =O[atTop] (fun n => (n : ℝ)) ∧
      prefixSquareMax (closedTrajectory p q truth s₀ (fun k => r k ω) (fun k => w k ω))
        =O[atTop] (fun n => (n : ℝ) ^ γ)) :
    ∀ᵐ ω ∂μ, ω ∈ C → ω ∉ closedFailure p q truth s₀ r w := by
  filter_upwards [hguo, hlocal] with ω hg hl hC
  obtain ⟨γ, hγ, hγ1, he, hm⟩ := hl hC
  apply not_not.mpr
  exact ⟨he, closed_loss_from_guo p q truth s₀ hS _ _ γ hγ hγ1 he hm hg⟩

end Paper002
