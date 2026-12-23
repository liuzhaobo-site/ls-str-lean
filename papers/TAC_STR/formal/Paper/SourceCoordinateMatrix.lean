import Paper.WeakRegressorLags
import Paper.CoordinateMetric
import Paper.CanonicalError

set_option autoImplicit false
open Real Matrix Polynomial PowerSeries Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.LocalEnergy
open GramCov.FrozenTracking

noncomputable def sourceCoordinateMatrix (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m) :
    Matrix (Fin (p+(q+1))) (Fin (m+(k+1))) ℝ:=
  let Γ:=LinearMap.toMatrix' (fullCoordinateMap p (q+1) m k Ac Bc S)*strongWhiteningBlock m (k+1) W
  fun a j=>Γ (finSumFinEquiv.symm a) (finSumFinEquiv.symm j)

theorem reindexed_block_action (p q m a : ℕ)
    (M : Matrix (Fin p ⊕Fin q) (Fin m ⊕Fin a) ℝ) (x : Vec m) (y : Vec a) :
    (fun i j=>M (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))*ᵥFin.append x y=
      fun i=>(M*ᵥSum.elim x y) (finSumFinEquiv.symm i) := by
  ext i
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_add,Fintype.sum_sum_type,Fin.append_left,Fin.append_right,
    finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,Sum.elim_inl,Sum.elim_inr]

theorem source_coordinate_parameter_action (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (e : Coordinates m (k+1)) :
    sourceCoordinateMatrix p q m k Ac Bc S W*ᵥcoordinateVector e=
      Fin.append (-(actualParameterMap p (q+1) m k Ac Bc S W e).1)
        (actualParameterMap p (q+1) m k Ac Bc S W e).2 := by
  let T:=fullCoordinateMap p (q+1) m k Ac Bc S
  have hh : (LinearMap.toMatrix' T*strongWhiteningBlock m (k+1) W)*ᵥ
      Sum.elim (WithLp.ofLp e.1) (WithLp.ofLp e.2)=
        signedParameterEquiv p (q+1) (actualParameterMap p (q+1) m k Ac Bc S W e) := by
    rw [←Matrix.mulVec_mulVec,strong_whitening_block_mulVec,LinearMap.toMatrix'_mulVec]
    rfl
  change (fun i j=>(LinearMap.toMatrix' T*strongWhiteningBlock m (k+1) W)
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))*ᵥFin.append (WithLp.ofLp e.1) (WithLp.ofLp e.2)=_
  rw [reindexed_block_action,hh]
  ext i
  refine Fin.addCases (fun a=>?_) (fun a=>?_) i <;>
    simp only [finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
      signedParameterEquiv,LinearEquiv.coe_mk,Fin.append_left,Fin.append_right,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply]
  all_goals rfl

theorem source_coordinate_weak_columns (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (a : Fin (p+(q+1))) (i : Fin (k+1)) :
    sourceCoordinateMatrix p q m k Ac Bc S W a (Fin.natAdd m i)=weakAppendMatrix p (q+1) k Ac Bc a i := by
  simp only [sourceCoordinateMatrix,finSumFinEquiv_symm_apply_natAdd,whitened_gamma_weak_columns,
    full_coordinate_weak_columns,weakAppendMatrix]

theorem source_coordinate_weak_action (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (φ : Vec (p+(q+1))) :
    (fun i=>((sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*ᵥφ) (Fin.natAdd m i))=
      (weakAppendMatrix p (q+1) k Ac Bc)ᵀ*ᵥφ := by
  ext i
  simp only [Matrix.mulVec,Matrix.transpose_apply,dotProduct,source_coordinate_weak_columns]

noncomputable def coordinatesOfVector (m a : ℕ) (x : Vec (m+a)) : Coordinates m a:=
  (WithLp.toLp 2 (fun i=>x (Fin.castAdd a i)),WithLp.toLp 2 (fun j=>x (Fin.natAdd m j)))

theorem coordinate_vector_inverse (m a : ℕ) (x : Vec (m+a)) :
    coordinateVector (coordinatesOfVector m a x)=x := by
  ext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
    simp only [coordinatesOfVector,coordinateVector,Fin.append_left,Fin.append_right]
  all_goals rfl

theorem source_coordinate_error_reconstruction (p q m k : ℕ) (truth estimate : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) :
    sourceCoordinateMatrix p q m k Ac Bc S W*ᵥ
      coordinateVector (canonicalError p q m k truth estimate Ac Bc S W hbij)=estimate-truth := by
  rw [source_coordinate_parameter_action]
  have hh:=congrArg (fun x : Vec (p+(q+1))=>x-truth)
    (canonical_error_reconstruction p q m k truth estimate Ac Bc S W hbij)
  simpa only [perturbedEstimate,add_sub_cancel_left] using hh

theorem source_coordinate_bijective (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) :
    Function.Bijective (fun x : Vec (m+(k+1))=>sourceCoordinateMatrix p q m k Ac Bc S W*ᵥx) := by
  constructor
  · intro x y hxy
    let e:=coordinatesOfVector m (k+1) x
    let f:=coordinatesOfVector m (k+1) y
    have hh : Fin.append (-(actualParameterMap p (q+1) m k Ac Bc S W e).1)
        (actualParameterMap p (q+1) m k Ac Bc S W e).2=
        Fin.append (-(actualParameterMap p (q+1) m k Ac Bc S W f).1)
          (actualParameterMap p (q+1) m k Ac Bc S W f).2 := by
      rw [←source_coordinate_parameter_action,←source_coordinate_parameter_action,
        show coordinateVector e=x from coordinate_vector_inverse m (k+1) x,
        show coordinateVector f=y from coordinate_vector_inverse m (k+1) y]
      exact hxy
    have hp : actualParameterMap p (q+1) m k Ac Bc S W e=actualParameterMap p (q+1) m k Ac Bc S W f:=by
      apply Prod.ext
      · ext i
        have hi:=congrFun hh (Fin.castAdd (q+1) i)
        simpa only [Fin.append_left,Pi.neg_apply,neg_inj] using hi
      · ext i
        simpa only [Fin.append_right] using congrFun hh (Fin.natAdd p i)
    have hef:=congrArg coordinateVector (hbij.1 hp)
    simpa only [e,f,coordinate_vector_inverse] using hef
  · intro v
    refine ⟨coordinateVector (canonicalError p q m k 0 v Ac Bc S W hbij),?_⟩
    simpa only [sub_zero] using source_coordinate_error_reconstruction p q m k 0 v Ac Bc S W hbij

end GramCov.LocalEnergy
