import Paper.LSModel

set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
namespace GramCov
open RLS

theorem closed_run_random_initial_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (p q : ℕ) (truth : Vec (p+(q+1)))
    (s₀ : Ω → ClosedState p q) (hs₀ : Measurable[F 0] s₀)
    (r w : ℕ → Ω → ℝ) (hr : ∀ j, Measurable[F 0] (r j))
    (hw : ∀ j, Measurable[F (j+1)] (w j)) (n : ℕ) :
    Measurable[F n] (fun ω => closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) := by
  induction n with
  | zero => exact hs₀
  | succ n ih =>
    exact @measurable_closed_step Ω (F (n+1)) p q truth _ _ _
      (ih.mono (F.mono (Nat.le_succ n)) le_rfl)
      ((hr n).mono (F.mono (Nat.zero_le (n+1))) le_rfl) (hw n)

theorem source_ls_restart_high_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v s K η : ℝ) (hv : 0 < v)
    (hs : 2 < s) (hs4 : s ≤ 4) (hη : 0 < η) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ (p q : ℕ) (truth : Vec (p+(q+1))) (F : Filtration ℕ mΩ)
        (s₀ : Ω → ClosedState p q) (r w : ℕ → Ω → ℝ),
      (∀ ω, (s₀ ω).1.2.PosDef) → Measurable[F 0] s₀ →
      (∀ n, Measurable[F 0] (r n)) → (∀ n, Measurable[F (n+1)] (w n)) →
      (∀ n, μ[w n | F n] =ᵐ[μ] fun _ => 0) →
      (∀ n, μ[(fun ω => w n ω ^ 2) | F n] =ᵐ[μ] fun _ => v) →
      (∀ n, Paper002.positiveConditionalMoment (F n) μ
        (fun ω => ENNReal.ofReal (|w n ω| ^ s)) ≤ᵐ[μ] fun _ => ENNReal.ofReal K) →
      (∀ᵐ ω ∂μ, ∀ n, closedGain p q
        (closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n) ≠ 0) →
      let run := fun n ω => closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let φ := fun n ω => closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let e := fun n ω => closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
      let h := fun n ω => leverage (run n ω).1.2 (φ n ω)
      let V := fun n ω => energy (run n ω).1.2 ((run n ω).1.1 - truth)
      (fun _ => 1 - η) ≤ᵐ[μ]
        μ[({ω | ∀ n : ℕ, V n ω + (∑ j ∈ Finset.range n, e j ω ^ 2 / (1 + h j ω)) ≤
          C * (V 0 ω + R + Real.log ((run n ω).1.2.det / (s₀ ω).1.2.det))}).indicator
          (fun _ => (1 : ℝ)) | F 0] := by
  obtain ⟨C, R, hC, hR, hprob⟩ := actual_ls_high_probability μ v s K η hv hs hs4 hη
  refine ⟨C, R, hC, hR, ?_⟩
  intro p q truth F s₀ r w hM hs₀ hr hw hmean hvariance hhigh hdefined
  dsimp only
  let run := fun n ω => closedRun p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let φ := fun n ω => closedTrajectory p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let e := fun n ω => φ n ω ⬝ᵥ truth - φ n ω ⬝ᵥ (run n ω).1.1
  let ε := fun n ω => closedResidual p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n
  let h := fun n ω => leverage (run n ω).1.2 (φ n ω)
  let V := fun n ω => energy (run n ω).1.2 ((run n ω).1.1 - truth)
  have hφ (n : ℕ) : Measurable[F n] (φ n) :=
    @measurable_closed_phi Ω (F n) p q _ _
      (closed_run_random_initial_adapted F p q truth s₀ hs₀ r w hr hw n)
      ((hr n).mono (F.mono (Nat.zero_le n)) le_rfl)
  have hp := hprob (p+(q+1)) truth F (fun ω => (s₀ ω).1.2) (fun ω => (s₀ ω).1.1) φ w hM
    hs₀.fst.snd hs₀.fst.fst hφ hw hmean hvariance hhigh
  dsimp only at hp
  have hi (n : ℕ) (ω : Ω) : information (s₀ ω).1.2 (fun j => φ j ω) n = (run n ω).1.2 :=
    (closed_information p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n).symm
  have ht (n : ℕ) (ω : Ω) : estimates (s₀ ω).1.2 (fun j => φ j ω)
      (fun j => φ j ω ⬝ᵥ truth + w j ω) (s₀ ω).1.1 n = (run n ω).1.1 :=
    (closed_estimates p q truth (s₀ ω) (fun j => r j ω) (fun j => w j ω) n).symm
  simp_rw [hi, ht] at hp
  let E : Set Ω := {ω | ∀ n : ℕ, V n ω + (∑ j ∈ Finset.range n, e j ω ^ 2 / (1 + h j ω)) ≤
    C * (V 0 ω + R + Real.log ((run n ω).1.2.det / (s₀ ω).1.2.det))}
  let A : Set Ω := {ω | ∀ n : ℕ, V n ω + (∑ j ∈ Finset.range n, ε j ω ^ 2 / (1 + h j ω)) ≤
    C * (V 0 ω + R + Real.log ((run n ω).1.2.det / (s₀ ω).1.2.det))}
  have heq : E.indicator (fun _ => (1 : ℝ)) =ᵐ[μ] A.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hdefined] with ω hgain
    have he (n : ℕ) : e n ω = ε n ω := by
      have hce := closed_ce p q (run n ω) (r n ω) (hgain n)
      change φ n ω ⬝ᵥ truth - φ n ω ⬝ᵥ (run n ω).1.1 = φ n ω ⬝ᵥ truth - r n ω
      exact congrArg (fun x => φ n ω ⬝ᵥ truth - x) hce
    have hmem : ω ∈ E ↔ ω ∈ A := by
      simp only [E, A, Set.mem_setOf_eq]
      simp_rw [he]
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hmem.mp hω)]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (not_congr hmem |>.mp hω)]
  exact hp.trans_eq (condExp_congr_ae heq)

end GramCov
