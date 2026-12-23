import Paper.MainAssembly
import Paper.InnovationBlocks
import Paper.NoiseUpdate

set_option autoImplicit false
namespace GramCov.Restart
open Real Matrix MeasureTheory ProbabilityTheory Paper002 Paper002.Moment
open scoped ProbabilityTheory ENNReal

theorem source_closed_run_restart (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (N n : ℕ) :
    Paper002.closedRun p q truth (Paper002.closedRun p q truth s₀ r w N)
      (fun j=>r (N+j)) (fun j=>w (N+j)) n=Paper002.closedRun p q truth s₀ r w (N+n) := by
  induction n with
  | zero=>simp only [Paper002.closedRun,Nat.add_zero]
  | succ n ih=>simp only [Paper002.closedRun,ih];rfl

theorem source_restart_actual_observations (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (N n : ℕ) :
    let sN:=Paper002.closedRun p q truth s₀ r w N
    Paper002.closedTrajectory p q truth sN (fun j=>r (N+j)) (fun j=>w (N+j)) n=
      Paper002.closedTrajectory p q truth s₀ r w (N+n) ∧
    Paper002.closedResidual p q truth sN (fun j=>r (N+j)) (fun j=>w (N+j)) n=
      Paper002.closedResidual p q truth s₀ r w (N+n) := by
  simp only [Paper002.closedTrajectory,Paper002.closedResidual,source_closed_run_restart,and_self]

theorem source_restart_initial_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω→Paper002.ClosedState p q) (hs : Measurable[F 0] s₀) (r w : ℕ→Ω→ℝ)
    (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j)) (N : ℕ) :
    Measurable[GramCov.shiftedFiltration F N 0]
      (fun ω=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) N) := by
  simpa only [GramCov.shiftedFiltration,Nat.add_zero] using
    Paper002.Moment.closed_run_initial_adapted F p q truth s₀ hs r w hr hw N

theorem source_restart_noise_data {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (r w : ℕ→Ω→ℝ) (κ s K : ℝ)
    (hr : ∀j,Measurable[F 0] (r j)) (hw : ∀j,Measurable[F (j+1)] (w j))
    (hmean : ∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)
    (hhigh : ∀j,positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)
    (N : ℕ) :
    let FN:=GramCov.shiftedFiltration F N
    (∀j,Measurable[FN 0] (r (N+j))) ∧
    (∀j,Measurable[FN (j+1)] (w (N+j))) ∧
    (∀j,μ[w (N+j)|FN j]=ᵐ[μ]fun _=>0) ∧
    (∀j,μ[(fun ω=>(w (N+j) ω)^2)|FN j]=ᵐ[μ]fun _=>κ) ∧
    (∀j,positiveConditionalMoment (FN j) μ (fun ω=>ENNReal.ofReal (|w (N+j) ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K) := by
  dsimp only
  refine ⟨?_,?_,fun j=>hmean (N+j),fun j=>hvar (N+j),fun j=>hhigh (N+j)⟩
  · intro j
    simpa only [GramCov.shiftedFiltration,Nat.add_zero] using
      (hr (N+j)).mono (F.mono (Nat.zero_le N)) le_rfl
  · intro j
    simpa only [GramCov.shiftedFiltration,Nat.add_assoc] using hw (N+j)

end GramCov.Restart
