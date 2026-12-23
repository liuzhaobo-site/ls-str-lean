import Paper.LSClosed
import Paper.EnergyControl

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Paper002 Paper002.Moment
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov.LocalEnergy

theorem closed_step_reuse (p q : ℕ) (truth : Vec (p+(q+1)))
    (s : Paper002.ClosedState p q) (r w : ℝ) :
    Paper002.closedStep p q truth s r w=GramCov.closedStep p q truth s r w := rfl

theorem closed_run_reuse (p q : ℕ) (truth : Vec (p+(q+1)))
    (s : Paper002.ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    Paper002.closedRun p q truth s r w n=GramCov.closedRun p q truth s r w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Paper002.closedRun,GramCov.closedRun,ih]
    exact closed_step_reuse p q truth _ (r n) (w n)

theorem closed_trajectory_reuse (p q : ℕ) (truth : Vec (p+(q+1)))
    (s : Paper002.ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    Paper002.closedTrajectory p q truth s r w n=GramCov.closedTrajectory p q truth s r w n := by
  dsimp only [Paper002.closedTrajectory,GramCov.closedTrajectory]
  rw [closed_run_reuse]
  rfl

theorem closed_residual_reuse (p q : ℕ) (truth : Vec (p+(q+1)))
    (s : Paper002.ClosedState p q) (r w : ℕ → ℝ) (n : ℕ) :
    Paper002.closedResidual p q truth s r w n=GramCov.closedResidual p q truth s r w n := by
  dsimp only [Paper002.closedResidual,GramCov.closedResidual]
  rw [closed_trajectory_reuse]

theorem reused_ls_restart_high_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v s K η : ℝ) (hv : 0 < v)
    (hs : 2 < s) (hs4 : s ≤ 4) (hη : 0 < η) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ (p q : ℕ) (truth : Vec (p+(q+1))) (F : Filtration ℕ mΩ)
        (s₀ : Ω → Paper002.ClosedState p q) (r w : ℕ → Ω → ℝ),
      (∀ ω, (s₀ ω).1.2.PosDef) → Measurable[F 0] s₀ →
      (∀ n, Measurable[F 0] (r n)) → (∀ n, Measurable[F (n+1)] (w n)) →
      (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => v) →
      (∀ n, Paper002.positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|w n ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K) →
      (∀ᵐ ω ∂μ, ∀ n, Paper002.closedGain p q
        (Paper002.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) ≠ 0) →
      let run := fun n ω => Paper002.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let φ := fun n ω => Paper002.closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let e := fun n ω => Paper002.closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let h := fun n ω => Paper002.leverage (run n ω).1.2 (φ n ω)
      let V := fun n ω => Paper002.energy (run n ω).1.2 ((run n ω).1.1 - truth)
      (fun _ => 1 - η) ≤ᵐ[μ]
        μ[({ω | ∀ n : ℕ, V n ω + (∑ j ∈ Finset.range n, e j ω ^ 2 / (1 + h j ω)) ≤
          C * (V 0 ω + R + Real.log ((run n ω).1.2.det / (s₀ ω).1.2.det))}).indicator
          (fun _ => (1 : ℝ)) | F 0] := by
  obtain ⟨C,R,hC,hR,happly⟩ := GramCov.source_ls_restart_high_probability μ v s K η hv hs hs4 hη
  refine ⟨C,R,hC,hR,?_⟩
  intro p q truth F s₀ r w hM hs₀ hr hw hmean hvariance hhigh hdefined
  have hdef : ∀ᵐ ω ∂μ,∀ n,GramCov.closedGain p q
      (GramCov.closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n)≠0 := by
    simpa only [closed_run_reuse] using hdefined
  have h := happly p q truth F s₀ r w hM hs₀ hr hw hmean hvariance hhigh hdef
  dsimp only at h ⊢
  simpa only [closed_run_reuse,closed_trajectory_reuse,closed_residual_reuse] using h

end GramCov.LocalEnergy
