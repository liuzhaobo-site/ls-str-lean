import Paper.BurstFullLower
import Paper.SourceQuadraticCoordinates
import Paper.CoordinateRLS
set_option autoImplicit false
open Real Matrix MeasureTheory ProbabilityTheory Filter Set Polynomial Asymptotics
open scoped ProbabilityTheory ENNReal BigOperators MatrixOrder Topology
namespace Paper002.Moment.BurstWindow
open GramCov.RecordMeasure

theorem reindexed_rectangular_action {d m : ℕ} (e : Fin m ≃ Fin d)
    (Γ : Matrix (Fin d) (Fin m) ℝ) (x : Vec m) :
    (Matrix.reindex (Equiv.refl (Fin d)) e Γ)*ᵥ(fun j => x (e.symm j))=Γ*ᵥx := by
  have hh := Matrix.submatrix_mulVec_equiv Γ (fun j => x (e.symm j)) id e.symm
  simpa only [Function.comp_def,Equiv.symm_symm,Equiv.symm_apply_apply] using hh

theorem reindexed_rectangular_injective {d m : ℕ} (e : Fin m ≃ Fin d)
    (Γ : Matrix (Fin d) (Fin m) ℝ) (hΓ : Function.Injective (fun x : Vec m => Γ*ᵥx)) :
    Function.Injective (fun x : Vec d => Matrix.reindex (Equiv.refl (Fin d)) e Γ*ᵥx) := by
  intro x y hxy
  have hx := reindexed_rectangular_action e Γ (fun i => x (e i))
  have hy := reindexed_rectangular_action e Γ (fun i => y (e i))
  simp only [Equiv.apply_symm_apply] at hx hy
  have he : (fun i => x (e i))=(fun i => y (e i)) := by
    apply hΓ
    change Γ*ᵥ(fun i => x (e i))=Γ*ᵥ(fun i => y (e i))
    change (Matrix.reindex (Equiv.refl (Fin d)) e Γ)*ᵥx=(Matrix.reindex (Equiv.refl (Fin d)) e Γ)*ᵥy at hxy
    rw [←hx,←hy]
    exact hxy
  ext j
  have hh := congrFun he (e.symm j)
  simpa only [Equiv.apply_symm_apply] using hh

theorem pulled_projection_quadratic {d m : ℕ} (e : Fin m ≃ Fin d)
    (P : Mat d) (x : Vec m) :
    (fun j => x (e.symm j)) ⬝ᵥ(P*ᵥ(fun j => x (e.symm j)))=
      x ⬝ᵥ((Matrix.reindex e.symm e.symm P)*ᵥx) := by
  have h := reindexed_quadratic_form e.symm P (fun j => x (e.symm j))
  simpa only [Equiv.symm_symm,Equiv.symm_apply_apply] using h.symm

theorem rectangular_burst_lower_transfer {d m : ℕ} (e : Fin m ≃ Fin d)
    (Γ : Matrix (Fin d) (Fin m) ℝ) (A P : Mat d) (c L J : ℝ)
    (h : ∀ x : Vec d,c*(L*‖WithLp.toLp 2 x‖^2+J*(x ⬝ᵥ(P*ᵥx)))≤
      x ⬝ᵥ(((Matrix.reindex (Equiv.refl (Fin d)) e Γ)ᵀ*A*(Matrix.reindex (Equiv.refl (Fin d)) e Γ))*ᵥx)) :
    ∀ v : Vec m,c*(L*‖WithLp.toLp 2 v‖^2+J*(v ⬝ᵥ((Matrix.reindex e.symm e.symm P)*ᵥv)))≤
      v ⬝ᵥ((Γᵀ*A*Γ)*ᵥv) := by
  intro v
  have hh := h (fun j => v (e.symm j))
  rw [euclidean_norm_equiv_reindex e v,pulled_projection_quadratic e P v,
    GramCov.LocalEnergy.rectangular_congruence_pairing,reindexed_rectangular_action,
    ←GramCov.LocalEnergy.rectangular_congruence_pairing] at hh
  exact hh

theorem pulled_projection_kernel {d m : ℕ} (e : Fin m ≃ Fin d) (P : Mat d) (v : Vec m) :
    (Matrix.reindex e.symm e.symm P)*ᵥv=0 ↔ P*ᵥ(fun j => v (e.symm j))=0 := by
  have he := Matrix.submatrix_mulVec_equiv P v e e
  change (Matrix.reindex e.symm e.symm P)*ᵥv=(P*ᵥ(fun j => v (e.symm j))) ∘ e at he
  rw [he]
  constructor
  · intro hz
    ext j
    have hh := congrFun hz (e.symm j)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,Pi.zero_apply] using hh
  · intro hz
    rw [hz]
    rfl

theorem actual_rectangular_projection_kernel (p q m : ℕ) (e : Fin m ≃ Fin (p+(q+1)))
    (truth : Vec (p+(q+1))) (Γ : Matrix (Fin (p+(q+1))) (Fin m) ℝ) (v : Vec m) :
    let Γs := Matrix.reindex (Equiv.refl (Fin (p+(q+1)))) e Γ
    let P := rangeProjection (actualImpulseGram p q truth Γs (p+(q+1)))
      (actual_impulse_gram_positive p q truth Γs (p+(q+1)))
    (Matrix.reindex e.symm e.symm P)*ᵥv=0 ↔ actualKernelNumerator p q truth (Γ*ᵥv)=0 := by
  dsimp only
  rw [pulled_projection_kernel,actual_projection_kernel_iff_numerator_zero,reindexed_rectangular_action]

theorem pulled_projection_properties {d m : ℕ} (e : Fin m ≃ Fin d) (P : Mat d)
    (hPs : Pᵀ=P) (hPi : P*P=P) :
    (Matrix.reindex e.symm e.symm P)ᵀ=Matrix.reindex e.symm e.symm P ∧
      (Matrix.reindex e.symm e.symm P)*(Matrix.reindex e.symm e.symm P)=Matrix.reindex e.symm e.symm P := by
  constructor
  · rw [←matrix_reindex_transpose,hPs]
  · rw [←matrix_reindex_product e.symm e.symm e.symm,hPi]

end Paper002.Moment.BurstWindow
