import Paper.LiteratureMatrixStopping
import Paper.B2ResidueUnion
import Paper.OuterApplication

set_option autoImplicit false
open MeasureTheory Matrix GramCov GramCov.SourceWeak GramCov.LiteratureMatrixStopping
open scoped ProbabilityTheory MatrixOrder BigOperators GramCov Matrix.Norms.Operator

namespace TAC.Delayed
open GramCov.RLS
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

-- main.tex 686–706. E_i Z_i ≥ cG_i for a bounded minorant suffices.
theorem delayed_comparison (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (hd : 0 < d) (h : ℕ) (hh : 0 < h)
    (X G Z : ℕ → Ω → Mat d)
    (hX : ∀ i, Measurable (X i)) (hG : ∀ i, Measurable (G i))
    (hZ : ∀ i, StronglyMeasurable[F i] (Z i))
    (h0 : ∀ i ω, 0 ≤ Z i ω) (h1 : ∀ i ω, Z i ω ≤ 1)
    (hZX : ∀ i ω, Z i ω ≤ X i ω) (c : ℝ)
    (hCE : ∀ i ≥ h, ∀ᵐ ω ∂μ, c • G i ω ≤ conditionalMatrix (F (i-h)) μ (Z i) ω)
    (η : ℝ) (hη : 0 < η) :
    (fun _ => 1-η) ≤ᵐ[μ]
    μ[({ω | ∀ N, ((1-Real.exp (-1))*c) • (∑ i ∈ Finset.Ico h N, G i ω)
      - (∑ i ∈ Finset.Ico h N, X i ω) ≤
      ((h:ℝ)*matrixLowerRadius d (η/h)) • (1:Mat d)}.indicator (fun _ => (1:ℝ))) | F 0] := by
  let D := fun i ω => ((1-Real.exp (-1))*c) • G i ω - X i ω
  have hm : ∀ i, Measurable (D i) :=
    fun i => ((hG i).const_smul ((1-Real.exp (-1))*c)).sub (hX i)
  have H (a : Fin h) :
      (fun _ => 1-η/h) ≤ᵐ[μ]
      μ[({ω | ∀ n, (∑ j ∈ Finset.range n,D (a.val+(j+1)*h) ω) ≤
        matrixLowerRadius d (η/h) • (1:Mat d)}.indicator (fun _ => (1:ℝ))) | F 0] := by
    let J := fun j : ℕ => a.val+(j+1)*h
    let P := residueFiltration F a.val h
    have he (j : ℕ) : J j = a.val+j*h+h := by dsimp [J]; ring
    have hc (j : ℕ) : ∀ᵐ ω ∂μ, c • G (J j) ω ≤ conditionalMatrix (P j) μ (Z (J j)) ω := by
      have r := hCE (J j) (by rw [he]; omega)
      rw [show J j - h = a.val+j*h by rw [he, Nat.add_sub_cancel]] at r
      exact r
    have hη' : 0 < η/(h:ℝ) := div_pos hη (by exact_mod_cast hh)
    have hp := bounded_matrix_comparison_probability μ P hd
      (normalized_matrix_lower_bound μ P d) (Z ∘ J) (X ∘ J) (G ∘ J)
      (fun j => hZ (J j)) (fun j => hX (J j)) (fun j => hG (J j))
      1 one_pos (fun j => h0 (J j)) (fun j ω => by rw [one_smul]; exact h1 (J j) ω)
      (fun j => hZX (J j)) c hc _ hη'
    have tr := conditional_comparison_lower_to_initial μ (F 0) (P 0)
      (F.mono (Nat.zero_le (a.val+0*h))) (P.le 0) _ _ hp
    simpa only [D,J,Finset.sum_sub_distrib,Finset.smul_sum,Function.comp_apply,one_mul] using tr
  simpa only [D,Finset.sum_sub_distrib,Finset.smul_sum] using
    conditional_residue_matrix_assembly μ (F 0) (F.le 0) D hm h hh _ η H

noncomputable def clip (A : Mat d) : Mat d := (1 + A.trace)⁻¹ • A

theorem clip_bounds (A : Mat d) (hA : 0 ≤ A) :
    0 ≤ clip A ∧ clip A ≤ 1 ∧ clip A ≤ A := by
  have ht := hA.posSemidef.trace_nonneg
  have hp : 0 < 1 + A.trace := by linarith
  have hi := inv_pos.mpr hp
  refine ⟨Matrix.nonneg_iff_posSemidef.mpr (hA.posSemidef.smul hi.le), ?_, ?_⟩
  · have hb : A ≤ (1 + A.trace) • (1:Mat d) := by
      rw [add_smul, one_smul]
      exact (positive_matrix_le_trace A hA.posSemidef).trans
        (le_add_of_nonneg_left (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one))
    simpa only [clip,smul_smul,inv_mul_cancel₀ hp.ne',one_smul] using
      matrix_smul_mono _ _ _ hi.le hb
  · have hb : A ≤ (1 + A.trace) • A := by
      rw [add_smul, one_smul]
      exact le_add_of_nonneg_right (Matrix.nonneg_iff_posSemidef.mpr (hA.posSemidef.smul ht))
    simpa only [clip,smul_smul,inv_mul_cancel₀ hp.ne',one_smul] using
      matrix_smul_mono _ _ _ hi.le hb

theorem trace_measurable (X : Ω → Mat d) (hX : Measurable X) :
    Measurable (fun ω => (X ω).trace) := by
  exact Finset.measurable_fun_sum Finset.univ fun i _ =>
    (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hX)

theorem clip_measurable (X : Ω → Mat d) (hX : Measurable X) :
    Measurable (fun ω => clip (X ω)) := by
  exact (measurable_const.add (trace_measurable X hX)).inv.smul hX

-- main.tex 689–706. The one-step comparison is deliberately explicit.
theorem trace_delayed_lower (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (hd : 0 < d) (h : ℕ) (hh : 0 < h)
    (X : ℕ → Ω → Mat d) (hX : ∀ i, Measurable[F i] (X i))
    (h0 : ∀ i ω, 0 ≤ X i ω) (c : ℝ)
    (hCE : ∀ i ≥ h, ∀ᵐ ω ∂μ, c • clip (conditionalMatrix (F (i-h)) μ (X i) ω)
      ≤ conditionalMatrix (F (i-h)) μ (fun ω => clip (X i ω)) ω) :
    (fun _ => (7:ℝ)/8) ≤ᵐ[μ]
    μ[({ω | ∀ N, ((1-Real.exp (-1))*c) •
      (∑ i ∈ Finset.Ico h N, clip (conditionalMatrix (F (i-h)) μ (X i) ω))
      - (∑ i ∈ Finset.Ico h N, X i ω) ≤
      ((h:ℝ)*matrixLowerRadius d ((1/8)/h)) • (1:Mat d)}.indicator (fun _ => (1:ℝ))) | F 0] := by
  rw [show (7:ℝ)/8 = 1 - 1/8 by norm_num]
  exact delayed_comparison μ F hd h hh X
    (fun i ω => clip (conditionalMatrix (F (i-h)) μ (X i) ω))
    (fun i ω => clip (X i ω))
    (fun i => (hX i).mono (F.le i) le_rfl)
    (fun i => clip_measurable _ (conditional_matrix_measurable _ μ (F.le _) _))
    (fun i => (clip_measurable (mΩ := F i) _ (hX i)).stronglyMeasurable)
    (fun i ω => (clip_bounds _ (h0 i ω)).1)
    (fun i ω => (clip_bounds _ (h0 i ω)).2.1)
    (fun i ω => (clip_bounds _ (h0 i ω)).2.2)
    c hCE _ (by norm_num)

end TAC.Delayed
