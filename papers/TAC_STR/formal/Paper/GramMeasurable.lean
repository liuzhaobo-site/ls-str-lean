import Paper.GramInverse
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FunProp

set_option autoImplicit false

namespace GramCov
open Matrix RLS MeasureTheory Filter
open scoped Topology

noncomputable def regularizedGramInverse {d : ℕ} (G : Mat d) (ε : ℝ) : Mat d :=
  (G * G + ε • (1 : Mat d))⁻¹ * G

theorem frame_scalar_identity {d : ℕ} (Q : Mat d) (hQ : Qᵀ * Q = 1) (ε : ℝ) :
    Q * diagonal (fun _ => ε) * Qᵀ = ε • (1 : Mat d) := by
  have hd : diagonal (fun _ : Fin d => ε) = ε • (1 : Mat d) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, h]
  rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, orthogonal_reverse Q hQ]

theorem regularized_gram_spectral {d : ℕ} (G : Mat d) (hG : G.IsHermitian)
    (ε : ℝ) (hε : 0 < ε) :
    regularizedGramInverse G ε = (hG.eigenvectorUnitary : Mat d) *
      diagonal (fun i => hG.eigenvalues i / (hG.eigenvalues i ^ 2 + ε)) *
      (hG.eigenvectorUnitary : Mat d)ᵀ := by
  let Q := (hG.eigenvectorUnitary : Mat d)
  let eig := hG.eigenvalues
  have hQ : Qᵀ * Q = 1 := gram_frame_orthogonal G hG
  have hG2 : G * G = Q * diagonal (fun i => eig i ^ 2) * Qᵀ := by
    conv_lhs => arg 1; rw [gram_spectral G hG]
    conv_lhs => arg 2; rw [gram_spectral G hG]
    simpa only [sq] using frame_product Q hQ eig eig
  have hE : G * G + ε • (1 : Mat d) = Q * diagonal (fun i => eig i ^ 2 + ε) * Qᵀ := by
    rw [hG2, ← frame_scalar_identity Q hQ ε, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
  let J := Q * diagonal (fun i => (eig i ^ 2 + ε)⁻¹) * Qᵀ
  have hJ : (G * G + ε • (1 : Mat d)) * J = 1 := by
    rw [hE]
    change (Q * diagonal _ * Qᵀ) * (Q * diagonal _ * Qᵀ) = _
    rw [frame_product Q hQ]
    have he : (fun i => (eig i ^ 2 + ε) * (eig i ^ 2 + ε)⁻¹) = fun _ => (1 : ℝ) := by
      funext i
      exact mul_inv_cancel₀ (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hε))
    rw [he]
    simpa using frame_scalar_identity Q hQ 1
  rw [regularizedGramInverse, Matrix.inv_eq_right_inv hJ]
  conv_lhs => arg 2; rw [gram_spectral G hG]
  change (Q * diagonal _ * Qᵀ) * (Q * diagonal _ * Qᵀ) = _
  rw [frame_product Q hQ]
  have he : (fun i => (eig i ^ 2 + ε)⁻¹ * eig i) = fun i => eig i / (eig i ^ 2 + ε) := by
    funext i
    rw [div_eq_mul_inv, mul_comm]
  rw [he]

theorem frame_entry {d : ℕ} (Q : Mat d) (a : Vec d) (i j : Fin d) :
    (Q * diagonal a * Qᵀ) i j = ∑ k, Q i k * a k * Q j k := by
  change (∑ k, (Q * diagonal a) i k * Q j k) = _
  simp only [Matrix.mul_diagonal]

theorem gram_inverse_entry_limit {d : ℕ} (G : Mat d) (hG : G.IsHermitian) (i j : Fin d) :
    Tendsto (fun n : ℕ => regularizedGramInverse G (1 / ((n : ℝ) + 1)) i j)
      atTop (𝓝 (gramInverse G hG i j)) := by
  have hcoeff (x : ℝ) : Tendsto (fun n : ℕ => x / (x ^ 2 + 1 / ((n : ℝ) + 1))) atTop (𝓝 x⁻¹) := by
    by_cases hx : x = 0
    · simp only [hx, zero_div, _root_.inv_zero]
      exact tendsto_const_nhds
    · have hnum : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
      have hden : Tendsto (fun n : ℕ => x ^ 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x ^ 2)) := by
        simpa only [add_zero] using
          (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun n : ℕ => x ^ 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x ^ 2 + 0)))
      have h := hnum.div hden (pow_ne_zero 2 hx)
      have he : x / x ^ 2 = x⁻¹ := by field_simp
      simpa only [he] using h
  have he (n : ℕ) : regularizedGramInverse G (1 / ((n : ℝ) + 1)) =
      (hG.eigenvectorUnitary : Mat d) *
        diagonal (fun k => hG.eigenvalues k / (hG.eigenvalues k ^ 2 + 1 / ((n : ℝ) + 1))) *
        (hG.eigenvectorUnitary : Mat d)ᵀ :=
    regularized_gram_spectral G hG _
      (div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
  have hentry (n : ℕ) : regularizedGramInverse G (1 / ((n : ℝ) + 1)) i j =
      ∑ k, (hG.eigenvectorUnitary : Mat d) i k *
        (hG.eigenvalues k / (hG.eigenvalues k ^ 2 + 1 / ((n : ℝ) + 1))) *
        (hG.eigenvectorUnitary : Mat d) j k := by
    rw [he n, frame_entry]
  have htarget : gramInverse G hG i j =
      ∑ k, (hG.eigenvectorUnitary : Mat d) i k * (hG.eigenvalues k)⁻¹ *
        (hG.eigenvectorUnitary : Mat d) j k := frame_entry _ _ i j
  simp only [hentry, htarget]
  exact tendsto_finset_sum _ fun k _ =>
    (tendsto_const_nhds.mul (hcoeff (hG.eigenvalues k))).mul tendsto_const_nhds

theorem measurable_matrix_inverse_entry {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (G : Ω → Mat d) (hG : ∀ i j, Measurable (fun ω => G ω i j)) (i j : Fin d) :
    Measurable (fun ω => (G ω)⁻¹ i j) := by
  letI : MeasurableSpace (Mat d) := inferInstanceAs (MeasurableSpace (Fin d → Fin d → ℝ))
  letI : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have hg : Measurable G := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr (hG i)
  have hd : Measurable (fun ω => (G ω).det) := continuous_id.matrix_det.measurable.comp hg
  have ha : Measurable (fun ω => (G ω).adjugate i j) :=
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_id.matrix_adjugate)).measurable.comp hg
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul] using hd.inv.mul ha

theorem measurable_gram_inverse_entry {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (G : Ω → Mat d) (hG : ∀ ω, (G ω).IsHermitian)
    (hg : ∀ i j, Measurable (fun ω => G ω i j)) (i j : Fin d) :
    Measurable (fun ω => gramInverse (G ω) (hG ω) i j) := by
  have hE (n : ℕ) : ∀ i j, Measurable (fun ω => (G ω * G ω +
      (1 / ((n : ℝ) + 1)) • (1 : Mat d)) i j) := by
    intro i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    exact (Finset.measurable_fun_sum _ fun k _ => (hg i k).mul (hg k j)).add measurable_const
  have hm (n : ℕ) : Measurable (fun ω => regularizedGramInverse (G ω)
      (1 / ((n : ℝ) + 1)) i j) := by
    simp only [regularizedGramInverse, Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun k _ =>
      (measurable_matrix_inverse_entry _ (hE n) i k).mul (hg k j)
  exact measurable_of_tendsto_metrizable hm
    (tendsto_pi_nhds.mpr fun ω => gram_inverse_entry_limit (G ω) (hG ω) i j)

theorem reference_gram_inverse_stronglyMeasurable {Ω I : Type*} [Fintype I]
    (m : MeasurableSpace Ω) {d : ℕ} (v : I → Ω → Vec d)
    (hv : ∀ j i, StronglyMeasurable[m] (fun ω => v j ω i)) (i j : Fin d) :
    StronglyMeasurable[m] (fun ω => gramInverse (referenceGram (fun j => v j ω))
      (reference_gram_positive (fun j => v j ω)).1 i j) := by
  letI : MeasurableSpace Ω := m
  have hg (i j : Fin d) : Measurable (fun ω => referenceGram (fun j => v j ω) i j) := by
    simp only [referenceGram, Matrix.sum_apply, Matrix.vecMulVec_apply]
    exact Finset.measurable_fun_sum _ fun k _ => (hv k i).measurable.mul (hv k j).measurable
  exact (measurable_gram_inverse_entry _ (fun ω => (reference_gram_positive (fun j => v j ω)).1)
    hg i j).stronglyMeasurable

end GramCov
