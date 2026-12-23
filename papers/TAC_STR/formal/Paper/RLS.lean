import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace GramCov.RLS

open Matrix

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

noncomputable def informationNext {d : ℕ} (S : Mat d) (φ : Vec d) : Mat d :=
  S + vecMulVec φ φ

noncomputable def leverage {d : ℕ} (S : Mat d) (φ : Vec d) : ℝ :=
  φ ⬝ᵥ (S⁻¹ *ᵥ φ)

noncomputable def update {d : ℕ} (S : Mat d) (estimate φ : Vec d) (y : ℝ) : Vec d :=
  estimate + ((y - φ ⬝ᵥ estimate) / (1 + leverage S φ)) • (S⁻¹ *ᵥ φ)

noncomputable def energy {d : ℕ} (S : Mat d) (error : Vec d) : ℝ :=
  error ⬝ᵥ (S *ᵥ error)

theorem outer_action {d : ℕ} (φ x : Vec d) :
    vecMulVec φ φ *ᵥ x = (φ ⬝ᵥ x) • φ := by
  ext i
  change (∑ j, φ i * φ j * x j) = (∑ j, φ j * x j) * φ i
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem information_positive {d : ℕ} (S : Mat d) (φ : Vec d) (hS : S.PosDef) :
    (informationNext S φ).PosDef := by
  apply hS.add_posSemidef
  constructor
  · ext i j
    simp [Matrix.conjTranspose, Matrix.vecMulVec, mul_comm]
  · intro x
    simp only [star_trivial, outer_action, dotProduct_smul]
    rw [dotProduct_comm x φ]
    exact mul_self_nonneg _

theorem leverage_nonnegative {d : ℕ} (S : Mat d) (φ : Vec d) (hS : S.PosDef) :
    0 ≤ leverage S φ := by
  simpa [leverage] using hS.inv.posSemidef.2 φ

theorem denominator_positive {d : ℕ} (S : Mat d) (φ : Vec d) (hS : S.PosDef) :
    0 < 1 + leverage S φ := by
  have := leverage_nonnegative S φ hS
  linarith

theorem inverse_action {d : ℕ} (S : Mat d) (φ : Vec d) (hS : S.PosDef) :
    S *ᵥ (S⁻¹ *ᵥ φ) = φ := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr (ne_of_gt hS.det_pos)),
    Matrix.one_mulVec]

theorem symmetric_action {d : ℕ} (S : Mat d) (x y : Vec d) (hS : S.PosDef) :
    x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) := by
  have hs : Sᵀ = S := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hS.isHermitian
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, dotProduct_comm]

theorem update_normal {d : ℕ} (S : Mat d) (estimate φ : Vec d) (y : ℝ)
    (hS : S.PosDef) :
    informationNext S φ *ᵥ update S estimate φ y = S *ᵥ estimate + y • φ := by
  have hq := inverse_action S φ hS
  have hd := ne_of_gt (denominator_positive S φ hS)
  simp only [informationNext, update, Matrix.add_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, hq, outer_action]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  dsimp [leverage] at hd ⊢
  field_simp
  ring

theorem update_error {d : ℕ} (S : Mat d) (estimate truth φ : Vec d) (w : ℝ) :
    update S estimate φ (φ ⬝ᵥ truth + w) - truth = update S (estimate - truth) φ w := by
  simp only [update, dotProduct_sub]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem error_energy {d : ℕ} (S : Mat d) (e φ : Vec d) (w : ℝ) (hS : S.PosDef) :
    energy (informationNext S φ) (update S e φ w) =
      energy S e + w ^ 2 - (w - φ ⬝ᵥ e) ^ 2 / (1 + leverage S φ) := by
  have hq := inverse_action S φ hS
  have hcross : (S⁻¹ *ᵥ φ) ⬝ᵥ (S *ᵥ e) = φ ⬝ᵥ e := by
    rw [symmetric_action S _ _ hS, hq, dotProduct_comm]
  have hd := ne_of_gt (denominator_positive S φ hS)
  simp only [energy, informationNext, update, Matrix.add_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, outer_action, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, hq, hcross]
  dsimp [leverage] at hd ⊢
  rw [dotProduct_comm e φ]
  rw [dotProduct_comm (S⁻¹ *ᵥ φ) φ]
  field_simp
  ring

theorem rls_energy_identity {d : ℕ} (S : Mat d) (estimate truth φ : Vec d)
    (reference w : ℝ) (hS : S.PosDef) (hCE : φ ⬝ᵥ estimate = reference) :
    energy (informationNext S φ) (update S estimate φ (φ ⬝ᵥ truth + w) - truth) =
      energy S (estimate - truth) + w ^ 2 -
        ((φ ⬝ᵥ truth - reference) + w) ^ 2 / (1 + leverage S φ) := by
  rw [update_error, error_energy S (estimate - truth) φ w hS, dotProduct_sub, hCE]
  ring

theorem rls_energy_bound {d : ℕ} (S : Mat d) (estimate truth φ : Vec d)
    (reference w : ℝ) (hS : S.PosDef) (hCE : φ ⬝ᵥ estimate = reference) :
    energy (informationNext S φ) (update S estimate φ (φ ⬝ᵥ truth + w) - truth) ≤
      energy S (estimate - truth) + w ^ 2 := by
  rw [rls_energy_identity S estimate truth φ reference w hS hCE]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (le_of_lt (denominator_positive S φ hS)))

noncomputable def information {d : ℕ} (S₀ : Mat d) (φ : ℕ → Vec d) (n : ℕ) : Mat d :=
  S₀ + ∑ j ∈ Finset.range n, vecMulVec (φ j) (φ j)

noncomputable def estimates {d : ℕ} (S₀ : Mat d) (φ : ℕ → Vec d) (y : ℕ → ℝ)
    (estimate₀ : Vec d) : ℕ → Vec d
  | 0 => estimate₀
  | n + 1 => update (information S₀ φ n) (estimates S₀ φ y estimate₀ n) (φ n) (y n)

theorem information_successor {d : ℕ} (S₀ : Mat d) (φ : ℕ → Vec d) (n : ℕ) :
    information S₀ φ (n + 1) = informationNext (information S₀ φ n) (φ n) := by
  simp [information, informationNext, Finset.sum_range_succ, add_assoc]

theorem information_positive_all {d : ℕ} (S₀ : Mat d) (φ : ℕ → Vec d)
    (hS : S₀.PosDef) (n : ℕ) : (information S₀ φ n).PosDef := by
  induction n with
  | zero => simpa [information] using hS
  | succ n ih => rw [information_successor]; exact information_positive _ _ ih

theorem normal_equation {d : ℕ} (S₀ : Mat d) (φ : ℕ → Vec d) (innovation : ℕ → ℝ)
    (estimate₀ truth : Vec d) (hS : S₀.PosDef) (n : ℕ) :
    information S₀ φ n *ᵥ
      (estimates S₀ φ (fun j => φ j ⬝ᵥ truth + innovation j) estimate₀ n - truth) =
      S₀ *ᵥ (estimate₀ - truth) + ∑ j ∈ Finset.range n, (innovation j) • φ j := by
  induction n with
  | zero => simp [information, estimates]
  | succ n ih =>
    rw [estimates, information_successor, update_error, update_normal _ _ _ _ (information_positive_all S₀ φ hS n)]
    rw [ih, Finset.sum_range_succ]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

end GramCov.RLS
