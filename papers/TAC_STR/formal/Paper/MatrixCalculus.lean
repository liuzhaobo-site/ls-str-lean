import Paper.EuclideanOperator
import Paper.RLS
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

set_option autoImplicit false
namespace GramCov
open Matrix RLS
open scoped MatrixOrder Matrix.Norms.Operator BigOperators

-- Actual scalar chord used in source main.tex333-334.
theorem negative_exponential_chord (θ x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-θ*x) ≤ 1-(1-Real.exp (-θ))*x := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-θ))
    (sub_nonneg.mpr hx1) hx0 (by ring : (1-x)+x=1)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at h
  have he : x*(-θ) = -θ*x := by ring
  rw [he] at h
  linarith

theorem normalized_matrix_spectrum {d : ℕ} (Z : Mat d)
    (hZ : 0 ≤ Z) (hI : Z ≤ 1) {x : ℝ} (hx : x ∈ spectrum ℝ Z) :
    0 ≤ x ∧ x ≤ 1 := by
  have hs : IsSelfAdjoint Z := hZ.posSemidef.isHermitian
  constructor
  · exact spectrum_nonneg_of_nonneg hZ hx
  · exact (le_algebraMap_iff_spectrum_le (R := ℝ) hs).1 (by simpa using hI) x hx

theorem normalized_matrix_exp_chord {d : ℕ} (Z : Mat d)
    (hZ : 0 ≤ Z) (hI : Z ≤ 1) (θ : ℝ) :
    cfc (fun x : ℝ => Real.exp (-θ*x)) Z ≤ 1-(1-Real.exp (-θ)) • Z := by
  have hs : IsSelfAdjoint Z := hZ.posSemidef.isHermitian
  have h := cfc_mono (a := Z) (fun x hx =>
    negative_exponential_chord θ x (normalized_matrix_spectrum Z hZ hI hx).1
      (normalized_matrix_spectrum Z hZ hI hx).2)
  have he : cfc (fun x : ℝ => 1-(1-Real.exp (-θ))*x) Z = 1-(1-Real.exp (-θ)) • Z := by
    rw [cfc_sub (fun _ : ℝ => 1) (fun x : ℝ => (1-Real.exp (-θ))*x) Z (by fun_prop) (by fun_prop),
      cfc_const 1 Z hs,cfc_const_mul_id (1-Real.exp (-θ)) Z hs]
    simp
  rwa [he] at h

theorem normalized_matrix_exp_lower {d : ℕ} (Z : Mat d)
    (hZ : 0 ≤ Z) (hI : Z ≤ 1) (θ : ℝ) (hθ : 0 ≤ θ) :
    Real.exp (-θ) • (1:Mat d) ≤ cfc (fun x : ℝ => Real.exp (-θ*x)) Z := by
  have hs : IsSelfAdjoint Z := hZ.posSemidef.isHermitian
  have h := algebraMap_le_cfc (fun x : ℝ => Real.exp (-θ*x)) (Real.exp (-θ)) Z (fun x hx => by
    apply Real.exp_le_exp.mpr
    have hx1 := (normalized_matrix_spectrum Z hZ hI hx).2
    nlinarith)
  simpa only [Matrix.algebraMap_eq_diagonal,Algebra.algebraMap_eq_smul_one] using h

theorem positive_matrix_log_le_sub_one {d : ℕ} (P : Mat d)
    (hP : P.PosDef) : CFC.log P ≤ P-1 := by
  have hs : IsSelfAdjoint P := hP.isHermitian
  have hp (x : ℝ) (hx : x ∈ spectrum ℝ P) : 0 < x := by
    obtain ⟨i,hi⟩ := hP.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
    rw [← hi]
    exact hP.eigenvalues_pos i
  have h := cfc_mono (a := P) (fun x hx => Real.log_le_sub_one_of_pos (hp x hx))
    (by exact Real.continuousOn_log.mono (fun x hx => (hp x hx).ne'))
  change cfc Real.log P ≤ P-1
  have he : cfc (fun x : ℝ => x-1) P = P-1 := by
    rw [cfc_sub (fun x : ℝ => x) (fun _ : ℝ => 1) P (by fun_prop) (by fun_prop),
      cfc_id' ℝ P hs,cfc_const 1 P hs]
    simp
  rwa [he] at h

theorem matrix_exp_scaled_cfc {d : ℕ} (Z : Mat d) (hZ : Z.IsHermitian) (θ : ℝ) :
    cfc (fun x : ℝ => Real.exp (-θ*x)) Z = NormedSpace.exp ℝ (-θ • Z) := by
  have he : cfc (fun x : ℝ => Real.exp (-θ*x)) Z = cfc Real.exp ((-θ) • Z) := by
    calc
      _ = cfc (fun x : ℝ => Real.exp ((-θ)*x)) Z := by
        congr 1
      _ = _ := cfc_comp_const_mul (-θ) Real.exp Z (by fun_prop) hZ
  simpa only [neg_smul] using he.trans
    (CFC.real_exp_eq_normedSpace_exp (IsSelfAdjoint.smul (IsSelfAdjoint.all (-θ)) hZ))

theorem trace_matrix_exponential {d : ℕ} (A : Mat d) (hA : A.IsHermitian) :
    Matrix.trace (NormedSpace.exp ℝ A) = ∑ i, Real.exp (hA.eigenvalues i) := by
  rw [← CFC.real_exp_eq_normedSpace_exp hA,hA.cfc_eq,Matrix.IsHermitian.cfc,
    Matrix.trace_mul_cycle,unitary.coe_star_mul_self,Matrix.one_mul,Matrix.trace_diagonal]
  simp [Function.comp_def]

theorem matrix_exponential_crossing_certificate {d : ℕ} (A : Mat d)
    (hA : A.IsHermitian) (R : ℝ) (hbad : ¬ A ≤ R • (1:Mat d)) :
    Real.exp R ≤ Matrix.trace (NormedSpace.exp ℝ A) := by
  have hn : ¬ ∀ x ∈ spectrum ℝ A, x ≤ R := by
    intro h
    apply hbad
    simpa only [Algebra.algebraMap_eq_smul_one] using (le_algebraMap_iff_spectrum_le (R := ℝ) hA).2 h
  push_neg at hn
  obtain ⟨x,hx,hR⟩ := hn
  obtain ⟨i,hi⟩ := hA.spectrum_real_eq_range_eigenvalues ▸ hx
  rw [trace_matrix_exponential A hA]
  apply (Real.exp_le_exp.mpr hR.le).trans
  rw [← hi]
  exact Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)

theorem matrix_positive_of_scalar_lower {d : ℕ} (P : Mat d) (ε : ℝ) (hε : 0 < ε)
    (hlower : ε • (1:Mat d) ≤ P) : P.PosDef := by
  have hεI : (ε • (1:Mat d)).PosDef := (show (1:Mat d).PosDef from Matrix.PosDef.one).smul hε
  have h := hεI.add_posSemidef (Matrix.le_iff.mp hlower)
  convert h using 1 <;> abel

theorem matrix_log_mgf_of_chord {d : ℕ} (P M : Mat d) (c ε : ℝ) (hε : 0 < ε)
    (hlower : ε • (1:Mat d) ≤ P) (hupper : P ≤ 1-c • M) :
    CFC.log P ≤ -(c • M) := by
  have hp := matrix_positive_of_scalar_lower P ε hε hlower
  have h := (positive_matrix_log_le_sub_one P hp).trans (sub_le_sub_right hupper 1)
  convert h using 1 <;> abel

end GramCov
