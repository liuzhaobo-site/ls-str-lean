import Paper.FrozenParameter

set_option autoImplicit false
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative
open scoped BigOperators
namespace GramCov.FrozenTracking

noncomputable def parameterErrorEmbedding (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m) :
    Coordinates m (k+1) →L[ℝ] EuclideanSpace ℝ (Fin (p+(q+1))) :=
  LinearMap.toContinuousLinearMap {
    toFun e:=WithLp.toLp 2 (Fin.append (-(actualParameterMap p (q+1) m k Ac Bc S W e).1)
      (actualParameterMap p (q+1) m k Ac Bc S W e).2)
    map_add' e f:=by
      ext i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
        simp [map_add,Fin.append_left,Fin.append_right,add_comm]
    map_smul' a e:=by
      ext i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
        simp [map_smul,Fin.append_left,Fin.append_right] }

theorem parameter_error_embedding_identity (p q m k : ℕ) (truth : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (e : Coordinates m (k+1)) :
    WithLp.toLp 2 (perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)-truth)=
      parameterErrorEmbedding p q m k Ac Bc S W e := by
  ext i
  simp [perturbedEstimate,parameterErrorEmbedding]

theorem parameter_error_embedding_bound (p q m k : ℕ) (truth : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (e : Coordinates m (k+1)) :
    ‖WithLp.toLp 2 (perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)-truth)‖≤
      ‖parameterErrorEmbedding p q m k Ac Bc S W‖*‖e‖ := by
  rw [parameter_error_embedding_identity]
  exact ContinuousLinearMap.le_opNorm _ e

theorem parameter_error_ball (p q m k : ℕ) (truth : Vec (p+(q+1))) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (e : Coordinates m (k+1)) (δ : ℝ)
    (he : ‖e‖≤δ/(1+‖parameterErrorEmbedding p q m k Ac Bc S W‖)) :
    ‖WithLp.toLp 2 (perturbedEstimate p q truth (actualParameterMap p (q+1) m k Ac Bc S W e)-truth)‖≤δ := by
  have hd : 0<1+‖parameterErrorEmbedding p q m k Ac Bc S W‖:=by positivity
  have hh:=(le_div_iff₀ hd).mp he
  exact (parameter_error_embedding_bound p q m k truth Ac Bc S W e).trans (by nlinarith [norm_nonneg e])

end GramCov.FrozenTracking
