import Paper.SourceCoordinateRLS
import Paper.SourceRestartModel
import Paper.BurstFullStateEndpoint
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Real Matrix Polynomial Paper002 Paper002.Moment
open scoped BigOperators MatrixOrder
namespace GramCov.LocalEnergy
open GramCov.FrozenDerivative GramCov.FrozenTracking Paper002.Moment.BurstWindow

theorem source_global_coordinate_information_mono (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N T : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    Γᵀ*(Paper002.closedRun p q truth s₀ r w N).1.2*Γ≤
      Γᵀ*(Paper002.closedRun p q truth s₀ r w (N+T)).1.2*Γ := by
  dsimp only
  rw [←GramCov.Restart.source_closed_run_restart p q truth s₀ r w N T]
  conv_rhs => rw [source_closed_coordinate_information]
  apply Matrix.le_iff.mpr
  simpa only [Paper002.information,add_sub_cancel_left] using
    GramCov.reference_sum_positive (fun j=>(sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*ᵥ
      Paper002.closedTrajectory p q truth (Paper002.closedRun p q truth s₀ r w N)
        (fun j=>r (N+j)) (fun j=>w (N+j)) j) T

theorem anisotropic_information_scalar_order {d : ℕ} (M P : Mat d) (hM : M.PosSemidef)
    (a L J : ℝ) (ha : 0≤a) (hL : 0≤L) (hJ : 0≤J)
    (hbound : ∀x : Vec d,a*(L*‖WithLp.toLp 2 x‖^2+J*‖WithLp.toLp 2 (P*ᵥx)‖^2)≤x ⬝ᵥ(M*ᵥx)) :
    (a*L) • (1:Mat d)≤M := by
  apply Matrix.le_iff.mpr
  refine ⟨hM.1.sub (Matrix.PosSemidef.one.smul (mul_nonneg ha hL)).1,?_⟩
  intro x
  change 0≤x ⬝ᵥ((M-(a*L) • (1:Mat d))*ᵥx)
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  have hxx : x ⬝ᵥx=‖WithLp.toLp 2 x‖^2:=by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs]
    simp only [pow_two]
  rw [hxx]
  have hh:=hbound x
  nlinarith only [hh,mul_nonneg (mul_nonneg ha hJ) (sq_nonneg ‖WithLp.toLp 2 (P*ᵥx)‖)]

-- The physical initial budget is a block of the original full expanded state.
theorem actual_full_state_physical_history_bound (p q m k a : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (P : Fin m → ℝ[X]) (cP : Fin m → ℕ → ℝ)
    (F : GramCov.RLS.Mat m) (c : Vec m) (V : Matrix (Fin (p+(q+1))) (Fin a) ℝ)
    (s₀ : ClosedState p q) (r w : ℕ → ℝ) (N : ℕ) :
    GuoBursts.physicalHistorySquare p q (Paper002.closedRun p q truth s₀ r w N)≤
      ‖WithLp.toLp 2 (actualFullExpandedState p q m k a truth Ac Bc P cP F c V s₀ r w N)‖^2 := by
  have hh:=Paper002.Moment.BurstWindow.actual_full_state_norm_squared p q m k a truth Ac Bc P cP F c V s₀ r w N
  nlinarith only [hh,sq_nonneg ‖WithLp.toLp 2 (GramCov.RecordMeasure.actualRecordState P Bc k (-(k:ℤ)) (N:ℤ)
      (GramCov.SourceWeak.polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
        GramCov.SourceWeak.polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) cP)‖,
    sq_nonneg ‖WithLp.toLp 2 (GramCov.linearNoiseRun F c (fun j (_ : Unit)=>w j) N ())‖,
    sq_nonneg ‖WithLp.toLp 2 (actualFullKernelState p q a truth V s₀ r w N)‖]

end GramCov.LocalEnergy
