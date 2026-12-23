import Paper.B2JointApplication
import Paper.SourcePredictability
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators
namespace GramCov.LocalEnergy
open Paper002.Moment.BurstWindow

noncomputable def coordinateVectorInverseLinear (m a : ℕ) : Vec (m+a) →ₗ[ℝ] Coordinates m a where
  toFun:=coordinatesOfVector m a
  map_add' x y:=by ext i <;> rfl
  map_smul' c x:=by ext i <;> rfl

noncomputable def sourceAnnihilatorParameterMap (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m) :
    Vec (m+(k+1)) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)):=
  (actualParameterMap p (q+1) m k Ac Bc S W).comp (coordinateVectorInverseLinear m (k+1))

theorem coordinates_of_coordinate_vector (m a : ℕ) (e : Coordinates m a) :
    coordinatesOfVector m a (coordinateVector e)=e := by
  ext i <;> simp only [coordinatesOfVector,coordinateVector,Fin.append_left,Fin.append_right] <;> rfl

theorem source_annihilator_parameter_vector (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m) (e : Coordinates m (k+1)) :
    sourceAnnihilatorParameterMap p q m k Ac Bc S W (coordinateVector e)=actualParameterMap p (q+1) m k Ac Bc S W e := by
  exact congrArg (actualParameterMap p (q+1) m k Ac Bc S W) (coordinates_of_coordinate_vector m (k+1) e)

theorem source_annihilator_gamma_action (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m) (x : Vec (m+(k+1))) :
    let T:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
    let G:=((signedParameterEquiv p (q+1)).toLinearMap.comp T).toMatrix'
    G*ᵥx=fun i=>(sourceCoordinateMatrix p q m k Ac Bc S W*ᵥx) (finSumFinEquiv i) := by
  dsimp only
  rw [LinearMap.toMatrix'_mulVec]
  have hh:=source_coordinate_parameter_action p q m k Ac Bc S W (coordinatesOfVector m (k+1) x)
  rw [coordinate_vector_inverse] at hh
  rw [hh]
  ext i
  cases i with
  | inl j=>simp only [signedParameterEquiv,LinearMap.coe_comp,Function.comp_apply,LinearEquiv.coe_toLinearMap,finSumFinEquiv_apply_left,Fin.append_left];rfl
  | inr j=>simp only [signedParameterEquiv,LinearMap.coe_comp,Function.comp_apply,LinearEquiv.coe_toLinearMap,finSumFinEquiv_apply_right,Fin.append_right];rfl

theorem source_annihilator_actual_coordinate (p q m k : ℕ) (truth : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (n : ℕ) :
    actualCoordinateRegressor p (q+1) (m+(k+1)) (sourceAnnihilatorParameterMap p q m k Ac Bc S W)
      (actualOutputSignal p q truth s₀ r w) (actualInputSignal p q truth s₀ r w) n=
      (sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w n := by
  let T:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
  let G:=((signedParameterEquiv p (q+1)).toLinearMap.comp T).toMatrix'
  have hG (a : Fin p⊕Fin (q+1)) (j : Fin (m+(k+1))) :
      G a j=sourceCoordinateMatrix p q m k Ac Bc S W (finSumFinEquiv a) j:=by
    have hh:=congrFun (source_annihilator_gamma_action p q m k Ac Bc S W (Pi.single j 1)) a
    change (G*ᵥPi.single j 1) a=(sourceCoordinateMatrix p q m k Ac Bc S W*ᵥPi.single j 1) (finSumFinEquiv a) at hh
    simpa [Matrix.mulVec_single] using hh
  rw [actual_regressor_signal_coordinates]
  ext j
  change (∑a : Fin p⊕Fin (q+1),G a j*signalRegressor p (q+1)
    (actualOutputSignal p q truth s₀ r w) (actualInputSignal p q truth s₀ r w) (n:ℤ) a)=
    ∑a : Fin (p+(q+1)),sourceCoordinateMatrix p q m k Ac Bc S W a j*
      (Fin.append (fun i : Fin p=>actualOutputSignal p q truth s₀ r w ((n:ℤ)-(i.val:ℤ)-1))
      (fun i : Fin (q+1)=>actualInputSignal p q truth s₀ r w ((n:ℤ)-(i.val:ℤ)))) a
  rw [Fintype.sum_sum_type]
  conv_rhs => rw [Fin.sum_univ_add]
  simp only [hG,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,signalRegressor,
    Sum.elim_inl,Sum.elim_inr,Fin.append_left,Fin.append_right]

end GramCov.LocalEnergy
