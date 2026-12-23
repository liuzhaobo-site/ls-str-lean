import Paper.SourceRestartInverse
import Paper.SourceQuadraticCoordinates

set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators
open Paper002.Moment.BurstWindow

theorem reindexed_positive_definite {m n : Type*} [Fintype m] [Fintype n]
    (e : m≃n) (A : Matrix m m ℝ) (hA : A.PosDef) : (Matrix.reindex e e A).PosDef := by
  refine ⟨hA.1.submatrix e.symm,?_⟩
  intro x hx
  let y:=fun i=>x (e i)
  have hy : y≠0:=by
    intro hz
    apply hx
    funext i
    have hh:=congrFun hz (e.symm i)
    simpa only [y,Equiv.apply_symm_apply,Pi.zero_apply] using hh
  have hh:=hA.2 y hy
  have he:=reindexed_quadratic_form e A y
  have hey : (fun j=>y (e.symm j))=x:=by funext j;simp only [y,Equiv.apply_symm_apply]
  rw [hey] at he
  simpa only [star_trivial,he] using hh

/-- The coordinate reordering applies to actual observed global rows, not only fixed-controller reference rows. -/
theorem source_actual_regressor_coordinate_reindex (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (n : ℕ) :
    let Γs:=LinearMap.toMatrix' ((fullCoordinateMap p (q+1) m k Ac Bc S).comp
      (Matrix.toLin' (strongWhiteningBlock m (k+1) W)))
    let v:=Γsᵀ*ᵥsignalRegressor p (q+1) (actualOutputSignal p q truth s₀ r w)
      (actualInputSignal p q truth s₀ r w) (n:ℤ)
    (sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w n=
      fun i=>v (finSumFinEquiv.symm i) := by
  dsimp only
  rw [actual_regressor_signal_coordinates,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin']
  ext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
    simp only [sourceCoordinateMatrix,Matrix.mulVec,Matrix.transpose_apply,dotProduct,
      Fin.sum_univ_add,Fintype.sum_sum_type,finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd,Fin.append_left,Fin.append_right,signalRegressor,
      Sum.elim_inl,Sum.elim_inr]

/-- The fixed original prior plus every actual global observed row equals the actual restart information matrix. -/
theorem source_original_prior_restart_information (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (N : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let Γs:=LinearMap.toMatrix' ((fullCoordinateMap p (q+1) m k Ac Bc S).comp
      (Matrix.toLin' (strongWhiteningBlock m (k+1) W)))
    let e : Fin m⊕Fin (k+1)≃Fin (m+(k+1)):=finSumFinEquiv
    let originalPrior:=Matrix.reindex e.symm e.symm (Γᵀ*s₀.1.2*Γ)
    let obs:=fun n : ℕ=>Γsᵀ*ᵥsignalRegressor p (q+1) (actualOutputSignal p q truth s₀ r w)
      (actualInputSignal p q truth s₀ r w) (n:ℤ)
    Matrix.reindex e e (originalPrior+∑n∈Finset.range N,Matrix.vecMulVec (obs n) (obs n))=
      Γᵀ*(Paper002.closedRun p q truth s₀ r w N).1.2*Γ := by
  dsimp only
  rw [source_closed_coordinate_information]
  ext i j
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sum_apply,
    Matrix.vecMulVec_apply,Equiv.symm_apply_apply,Paper002.information]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hh:=source_actual_regressor_coordinate_reindex p q m k truth Ac Bc S W s₀ r w n
  dsimp only at hh
  rw [hh]

/-- The negative weak history is fixed by the original initialization and independent of all future controls and innovations. -/
theorem source_original_weak_history (p q : ℕ) (truth : Vec (p+(q+1))) (s₀ : Paper002.ClosedState p q)
    (Ac Bc : ℝ[X]) (r w : ℕ→ℝ) (t : ℤ) (ht : t<0) :
    (polynomialFilter Bc (actualInputSignal p q truth s₀ r w)-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ r w)) t=
    (polynomialFilter Bc (actualInputSignal p q truth s₀ 0 0)-
      polynomialFilter Ac (actualOutputSignal p q truth s₀ 0 0)) t := by
  have hi (j : ℤ) (hj : j<0) : actualInputSignal p q truth s₀ r w j=actualInputSignal p q truth s₀ 0 0 j:=by
    cases j with
    | ofNat n=>change (n:ℤ)<0 at hj;omega
    | negSucc n=>rfl
  have ho (j : ℤ) (hj : j<0) : actualOutputSignal p q truth s₀ r w j=actualOutputSignal p q truth s₀ 0 0 j:=by
    cases j with
    | ofNat n=>change (n:ℤ)<0 at hj;omega
    | negSucc n=>rfl
  simp only [Pi.sub_apply,polynomial_filter_coefficients]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [hi (t-(j:ℤ)) (by omega)]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [ho (t-(j:ℤ)) (by omega)]

end GramCov.RecordMeasure
