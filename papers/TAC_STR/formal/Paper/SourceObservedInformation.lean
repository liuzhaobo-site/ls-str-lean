import Paper.SourceInformationAbsorption
import Paper.SourceInformationUpper

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators
open Paper002.Moment.BurstWindow

/-- The physical observed rows in B.2 are exactly the actual closed-loop rows of the same source coordinate matrix. -/
theorem source_actual_observed_signal_row (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (n : ℕ) :
    let T:=sourceFiniteParameterMap p (q+1) m k Ac Bc S W
    let Γ:=LinearMap.toMatrix' ((signedParameterEquiv p (q+1)).toLinearMap.comp T)
    Γᵀ*ᵥsignalRegressor p (q+1) (actualOutputSignal p q truth s₀ r w)
      (actualInputSignal p q truth s₀ r w) (n:ℤ)=
      (sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w n := by
  dsimp only
  rw [actual_regressor_signal_coordinates]
  ext i
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_add,Matrix.transpose_apply,
    source_finite_parameter_matrix,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
    Fin.append_left,Fin.append_right,signalRegressor,Sum.elim_inl,Sum.elim_inr]

/-- The actual joint B.2 event controls the true closedRun information, preserving the original prior and its actual observed prefix. -/
theorem source_actual_joint_information_lower (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (A B Ac Bc : ℝ[X]) (hA : (A-1).natDegree≤p) (hB : B.natDegree<q+1)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) (δ : ℝ) (hδ : 0≤δ) :
    ∃Cf : ℝ,0<Cf ∧ ∀(s₀ : Paper002.ClosedState p q)(r w : ℕ→ℝ)(edge N : ℕ)(cComp E : ℝ),
      let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
      let T:=sourceFiniteParameterMap p (q+1) m k Ac Bc S W
      let ee:=fun j=>coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij)
      let Y:=actualOutputSignal p q truth s₀ r w
      let U:=actualInputSignal p q truth s₀ r w
      let mref:=fun t=>frozenComparisonReference p (q+1) (m+(k+1)) A B T (causalSignal r) (t:ℤ)
      let CC:=fun t=>frozenComparisonNoise p (q+1) (m+(k+1)) A B T (ee (t-(p+(q+1)-1)))
      let ζ:=fun t=>actualAnnihilatorRemainderPair p (q+1) (m+(k+1)) A B T ee Y U (causalSignal r) t
      let Eprime:=E/2+∑t∈Finset.Ico edge N,((ζ t).2^2+∑i : Fin (m+(k+1)),(ζ t).1 i^2)
      p+(q+1)-1≤edge→(∀j<N,‖WithLp.toLp 2 (ee j)‖≤δ)→
      actualJointPrincipalStatement p (q+1) (m+(k+1)) A B T ee Y U (causalSignal r) cComp E edge N→
      ∀x : Vec (m+(k+1)),
        x ⬝ᵥ((Γᵀ*s₀.1.2*Γ)*ᵥx)+(cComp/(2*Cf))*(∑t∈Finset.Ico edge N,
          ((x ⬝ᵥmref t)^2+x ⬝ᵥ((CC t*(CC t)ᵀ)*ᵥx)))-
          (Eprime/Cf)*‖WithLp.toLp 2 x‖^2≤
        x ⬝ᵥ((Γᵀ*(Paper002.closedRun p q truth s₀ r w N).1.2*Γ)*ᵥx) := by
  obtain ⟨Cf,hCf,hjoint⟩:=source_actual_joint_information p (q+1) (m+(k+1)) A B hA hB
    (sourceFiniteParameterMap p (q+1) m k Ac Bc S W) δ hδ
  refine ⟨Cf,hCf,?_⟩
  intro s₀ r w edge N cComp E
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let T:=sourceFiniteParameterMap p (q+1) m k Ac Bc S W
  let ee:=fun j=>coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij)
  intro hedge hsmall hcomp x
  have hh:=hjoint ee (actualOutputSignal p q truth s₀ r w) (actualInputSignal p q truth s₀ r w)
    (causalSignal r) edge N cComp E hedge hsmall hcomp x
  dsimp only at hh
  simp_rw [source_actual_observed_signal_row p q m k truth Ac Bc S W s₀ r w] at hh
  rw [source_closed_coordinate_information,information_quadratic_prefix]
  apply (mul_le_mul_right hCf).mp
  field_simp
  nlinarith only [hh]

end GramCov.RecordMeasure
