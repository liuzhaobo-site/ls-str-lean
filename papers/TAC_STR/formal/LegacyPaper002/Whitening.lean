import LegacyPaper002.MatrixBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic

set_option autoImplicit false
open Real Matrix MeasureTheory Set Function
open scoped MatrixOrder
namespace Paper002.Moment

theorem matrix_psd_closed (d : ℕ) : IsClosed {A : Mat d | A.PosSemidef} := by
  have hH : IsClosed {A : Mat d | A.IsHermitian} :=
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  have hQ (x : Vec d) : Continuous (fun A : Mat d => x ⬝ᵥ (A *ᵥ x)) := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hAll : IsClosed {A : Mat d | ∀ x : Vec d, 0 ≤ x ⬝ᵥ (A *ᵥ x)} := by
    simpa only [setOf_forall] using isClosed_iInter (fun x : Vec d => isClosed_le continuous_const (hQ x))
  simpa only [Matrix.PosSemidef, star_trivial, setOf_and] using hH.inter hAll

abbrev PSDMatrix (d : ℕ) := {A : Mat d // A.PosSemidef}
noncomputable def squarePSD {d : ℕ} (A : PSDMatrix d) : PSDMatrix d := ⟨A.val ^ 2, A.property.pow 2⟩
noncomputable def sqrtPSD {d : ℕ} (A : PSDMatrix d) : PSDMatrix d :=
  ⟨CFC.sqrt A.val, (CFC.sqrt_nonneg A.val).posSemidef⟩

theorem square_psd_continuous (d : ℕ) : Continuous (@squarePSD d) :=
  (continuous_subtype_val.pow 2).subtype_mk _

theorem square_psd_injective (d : ℕ) : Injective (@squarePSD d) := by
  intro A B h
  apply Subtype.ext
  exact (CFC.sq_eq_sq_iff A.val B.val A.property.nonneg B.property.nonneg).mp (congrArg Subtype.val h)

theorem sqrt_psd_measurable (d : ℕ) : Measurable (@sqrtPSD d) := by
  letI : PolishSpace (Mat d) := inferInstanceAs (PolishSpace (Fin d → Fin d → ℝ))
  letI : PolishSpace (PSDMatrix d) := (matrix_psd_closed d).polishSpace
  have hEmb := (square_psd_continuous d).measurableEmbedding (square_psd_injective d)
  apply hEmb.measurable_comp_iff.mp
  have he : (@squarePSD d) ∘ (@sqrtPSD d) = id := by
    funext A
    apply Subtype.ext
    exact CFC.sq_sqrt A.val A.property.nonneg
  rw [he]
  exact measurable_id

theorem matrix_sqrt_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (A : Ω → Mat d) (hA : Measurable A) (hP : ∀ ω, (A ω).PosSemidef) :
    Measurable (fun ω => CFC.sqrt (A ω)) := by
  have h : Measurable (fun ω => sqrtPSD (⟨A ω, hP ω⟩ : PSDMatrix d)) :=
    (sqrt_psd_measurable d).comp (hA.subtype_mk (h := hP))
  exact measurable_subtype_coe.comp h

noncomputable def inverseSqrt {d : ℕ} (A : Mat d) : Mat d := CFC.sqrt A⁻¹

theorem inverse_sqrt_positive {d : ℕ} (A : Mat d) (hA : A.PosDef) :
    (inverseSqrt A).PosDef := hA.inv.posDef_sqrt

theorem inverse_sqrt_square {d : ℕ} (A : Mat d) (hA : A.PosDef) :
    inverseSqrt A * inverseSqrt A = A⁻¹ :=
  CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg

theorem matrix_whitening {d : ℕ} (A : Mat d) (hA : A.PosDef) :
    inverseSqrt A * A * inverseSqrt A = 1 := by
  let C := inverseSqrt A
  have hC := inverse_sqrt_positive A hA
  have hCl : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr (ne_of_gt hC.det_pos))
  have hAl : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (ne_of_gt hA.det_pos))
  calc
    C * A * C = (C⁻¹ * (C * C)) * A * C := by rw [← mul_assoc C⁻¹ C C, hCl, one_mul]
    _ = C⁻¹ * (A⁻¹ * A) * C := by rw [inverse_sqrt_square A hA]; simp only [mul_assoc]
    _ = 1 := by rw [hAl, mul_one, hCl]

theorem inverse_sqrt_energy {d : ℕ} (A : Mat d) (hA : A.PosDef) (N : Vec d) :
    ‖WithLp.toLp 2 (inverseSqrt A *ᵥ N)‖ ^ 2 = N ⬝ᵥ (A⁻¹ *ᵥ N) := by
  rw [← coordinate_square_euclidean]
  have he (x : Vec d) : coordinateSquare x = x ⬝ᵥ x := by simp [coordinateSquare, dotProduct, pow_two]
  rw [he, symmetric_action (inverseSqrt A) (inverseSqrt A *ᵥ N) N (inverse_sqrt_positive A hA),
    mulVec_mulVec, inverse_sqrt_square A hA]

theorem inverse_sqrt_rows {d : ℕ} (A : Mat d) (hA : A.PosDef) (i : Fin d) :
    (fun j => inverseSqrt A i j) ⬝ᵥ (A *ᵥ (fun j => inverseSqrt A i j)) = 1 := by
  let C := inverseSqrt A
  let e : Vec d := Pi.single i 1
  have hC := inverse_sqrt_positive A hA
  have hs : Cᵀ = C := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hC.isHermitian
  have he : (fun j => C i j) = C *ᵥ e := by
    ext j
    rw [Matrix.mulVec_single_one]
    exact (congrFun (congrFun hs i) j).symm
  change (fun j => C i j) ⬝ᵥ (A *ᵥ (fun j => C i j)) = 1
  rw [he]
  calc
    _ = e ⬝ᵥ (C *ᵥ (A *ᵥ (C *ᵥ e))) := by
      rw [dotProduct_comm (C *ᵥ e) (A *ᵥ (C *ᵥ e))]
      exact symmetric_action C _ e hC
    _ = 1 := by
      rw [mulVec_mulVec, mulVec_mulVec, matrix_whitening A hA, one_mulVec]
      simp only [e, dotProduct_single_one, Pi.single_eq_same]

theorem inverse_sqrt_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (A : Ω → Mat d) (hA : Measurable A) (hP : ∀ ω, (A ω).PosDef) :
    Measurable (fun ω => inverseSqrt (A ω)) :=
  matrix_sqrt_measurable _ ((measurable_matrix_inverse d).comp hA) (fun ω => (hP ω).inv.posSemidef)

end Paper002.Moment
