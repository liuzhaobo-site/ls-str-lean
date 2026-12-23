import LegacyPaper002.RLS
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Paper002

open Matrix

noncomputable def exampleEstimate : Vec 2 := ![1, 0]
noncomputable def exampleTruth : Vec 2 := ![1, (1 : ℝ) / 2]

structure ExampleState where
  estimate : Vec 2
  information : Mat 2
  previousInput : ℝ
  output : ℝ

noncomputable def exampleInput (s : ExampleState) : ℝ :=
  -(s.estimate 1 * s.previousInput) / s.estimate 0

noncomputable def exampleRegressor (s : ExampleState) : Vec 2 :=
  ![exampleInput s, s.previousInput]

noncomputable def exampleStep (s : ExampleState) (innovation : ℝ) : ExampleState :=
  let u := exampleInput s
  let φ := exampleRegressor s
  let y := u + (1 / 2 : ℝ) * s.previousInput + innovation
  ⟨update s.information s.estimate φ y, informationNext s.information φ, u, y⟩

noncomputable def exampleRun (P₀ : Mat 2) (innovation : ℕ → ℝ) : ℕ → ExampleState
  | 0 => ⟨exampleEstimate, P₀⁻¹, 0, 0⟩
  | n + 1 => exampleStep (exampleRun P₀ innovation n) (innovation n)

theorem example_invariant (P₀ : Mat 2) (_hP : P₀.PosDef) (innovation : ℕ → ℝ) (n : ℕ) :
    (exampleRun P₀ innovation n).estimate = exampleEstimate ∧
      (exampleRun P₀ innovation n).information = P₀⁻¹ ∧
      (exampleRun P₀ innovation n).previousInput = 0 := by
  have hzero : (![0, 0] : Vec 2) = 0 := by
    ext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
  induction n with
  | zero => simp [exampleRun]
  | succ n ih =>
    rcases ih with ⟨he, hI, hu⟩
    simp [exampleRun, exampleStep, exampleInput, exampleRegressor, he, hI, hu,
      update, informationNext, leverage, hzero]

theorem example_identities (P₀ : Mat 2) (hP : P₀.PosDef) (innovation : ℕ → ℝ) (n : ℕ) :
    exampleInput (exampleRun P₀ innovation n) = 0 ∧
      exampleRegressor (exampleRun P₀ innovation n) = 0 ∧
      (exampleRun P₀ innovation (n + 1)).output = innovation n ∧
      (exampleRun P₀ innovation n).estimate = exampleEstimate := by
  rcases example_invariant P₀ hP innovation n with ⟨he, hI, hu⟩
  simp [exampleInput, exampleRegressor, exampleRun, exampleStep, he, hu]

theorem example_wrong_estimate : exampleEstimate ≠ exampleTruth := by
  intro h
  have hlast := congrFun h 1
  norm_num [exampleEstimate, exampleTruth] at hlast

theorem example_residual_zero (P₀ : Mat 2) (hP : P₀.PosDef) (innovation : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, (exampleTruth ⬝ᵥ exampleRegressor (exampleRun P₀ innovation j)) ^ 2) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [(example_identities P₀ hP innovation j).2.1]
  simp

theorem example_gain_nonzero (P₀ : Mat 2) (hP : P₀.PosDef) (innovation : ℕ → ℝ) (n : ℕ) :
    (exampleRun P₀ innovation n).estimate 0 ≠ 0 := by
  rw [(example_invariant P₀ hP innovation n).1]
  norm_num [exampleEstimate]

theorem example_covariance (P₀ : Mat 2) (hP : P₀.PosDef) (innovation : ℕ → ℝ) (n : ℕ) :
    (exampleRun P₀ innovation n).information⁻¹ = P₀ := by
  rw [(example_invariant P₀ hP innovation n).2.1]
  letI := hP.isUnit.invertible
  exact Matrix.inv_inv_of_invertible P₀

theorem example_minimum_phase (z : ℂ) (hz : ‖z‖ ≤ 1) :
    1 + (1 / 2 : ℂ) * z ≠ 0 := by
  intro h
  have heq : z = -2 := by
    calc
      z = 2 * (1 + (1 / 2 : ℂ) * z) - 2 := by ring
      _ = -2 := by rw [h]; ring
  rw [heq] at hz
  norm_num at hz

theorem example_tracking_prefix (P₀ : Mat 2) (hP : P₀.PosDef) (sigma : ℝ)
    (_hsigma : sigma ≠ 0) (innovation : ℕ → ℝ)
    (hsign : ∀ j, innovation j = sigma ∨ innovation j = -sigma) (N : ℕ) :
    (∑ j ∈ Finset.range N, (exampleRun P₀ innovation (j + 1)).output ^ 2) =
      (N : ℝ) * sigma ^ 2 := by
  have hsquare (j : ℕ) : (exampleRun P₀ innovation (j + 1)).output ^ 2 = sigma ^ 2 := by
    rw [(example_identities P₀ hP innovation j).2.2.1]
    rcases hsign j with h | h
    · rw [h]
    · rw [h]; ring
  simp_rw [hsquare]
  simp

end Paper002
