import Paper.SourceInverseCoordinates
import Paper.SourceCoordinateRLS
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Real Matrix Paper002 Paper002.Moment
open scoped BigOperators
namespace GramCov.RecordMeasure

-- latex/main.tex:1026-1033. The original physical LS determinant ratio is exactly the same in the paper's actual rectangular coordinates.
theorem rectangular_congruence_det_factor {d m : ℕ} (e : Fin m ≃ Fin d)
    (Γ : Matrix (Fin d) (Fin m) ℝ) (A : Mat d) :
    (Γᵀ*A*Γ).det=(Matrix.reindex (Equiv.refl (Fin d)) e Γ).det^2*A.det := by
  have he:=Matrix.det_reindex_self e (Γᵀ*A*Γ)
  rw [matrix_reindex_congruence (Equiv.refl (Fin d)) e Γ A] at he
  have hr : Matrix.reindex (Equiv.refl (Fin d)) (Equiv.refl (Fin d)) A=A := by rfl
  rw [hr,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at he
  nlinarith only [he]

theorem rectangular_congruence_det_ratio {d m : ℕ} (e : Fin m ≃ Fin d)
    (Γ : Matrix (Fin d) (Fin m) ℝ) (A B : Mat d) (hB : B.PosDef) (hΓB : (Γᵀ*B*Γ).PosDef) :
    (Γᵀ*A*Γ).det/(Γᵀ*B*Γ).det=A.det/B.det := by
  have hg : (Matrix.reindex (Equiv.refl (Fin d)) e Γ).det^2≠0 := by
    intro hz
    have hp:=hΓB.det_pos
    rw [rectangular_congruence_det_factor e Γ B,hz,zero_mul] at hp
    linarith
  have hg₁ : (Matrix.reindex (Equiv.refl (Fin d)) e Γ).det≠0 := by
    intro hz
    exact hg (by rw [hz,zero_pow (by norm_num : (2:ℕ)≠0)])
  rw [rectangular_congruence_det_factor e Γ A,rectangular_congruence_det_factor e Γ B]
  field_simp [hg₁,hB.det_pos.ne']

end GramCov.RecordMeasure
