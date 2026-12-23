import Paper.SourceDirectStrongBounds

set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators

noncomputable def sourceFiniteCoordinates (m a : ℕ) : Vec (m+a)→ₗ[ℝ] Coordinates m a where
  toFun:=coordinatesOfVector m a
  map_add' x y:=by ext i <;> rfl
  map_smul' c x:=by ext i <;> rfl

noncomputable def sourceFiniteParameterMap (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ))) (W : GramCov.RLS.Mat m) :
    Vec (m+(k+1))→ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ)):=
  (actualParameterMap p q m k Ac Bc S W).comp (sourceFiniteCoordinates m (k+1))

theorem source_finite_parameter_coordinates (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ))) (W : GramCov.RLS.Mat m)
    (e : Coordinates m (k+1)) :
    sourceFiniteParameterMap p q m k Ac Bc S W (coordinateVector e)=actualParameterMap p q m k Ac Bc S W e := by
  apply congrArg (actualParameterMap p q m k Ac Bc S W)
  apply Prod.ext <;> ext i <;> simp [sourceFiniteCoordinates,coordinatesOfVector,coordinateVector]

/-- Self contraction cancels the fitted error terms in the actual varying frozen covariance. -/
theorem source_actual_frozen_residual_covariance (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (e : Vec (m+(k+1))) :
    let T:=sourceFiniteParameterMap p q m k Ac Bc S W
    let CC:=frozenComparisonNoise p q (m+(k+1)) (1+D*Ac) (D*Bc) T e
    let β:=WithLp.toLp 2 (fun i : Fin m=>e (Fin.castAdd (k+1) i))
    e ⬝ᵥ((CC*CCᵀ)*ᵥe)=
      ‖nonconstantCoefficients (p+q-1) (D*(X*Polynomial.ofFn m (Wᵀ*ᵥWithLp.ofLp β)))‖^2 := by
  dsimp only
  let T:=sourceFiniteParameterMap p q m k Ac Bc S W
  let x:=T e
  let Γ:=((signedParameterEquiv p q).toLinearMap.comp T).toMatrix'
  let raw:=rawNoiseMatrix (p+q-1) p q (1+D*Ac+outputIncrement p x.1) (D*Bc+Polynomial.ofFn q x.2)
  have hg : Γ*ᵥe=signedParameterEquiv p q x:=by
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hn:=actual_numerator_independent p q m k D Ac Bc hAc hA hB hsize S hS W (coordinatesOfVector m (k+1) e)
  rw [actual_numerator_operator_polynomial] at hn
  have hnum : Bc*outputIncrement p x.1-Ac*Polynomial.ofFn q x.2=
      X*Polynomial.ofFn m (Wᵀ*ᵥ(fun i : Fin m=>e (Fin.castAdd (k+1) i))):=by
    calc _=physicalNumerator Ac Bc (1+D*Ac+outputIncrement p x.1) (D*Bc+Polynomial.ofFn q x.2):=by
           dsimp only [physicalNumerator];ring
         _=_:=hn
  change e ⬝ᵥ(((Γᵀ*chronologicalMatrix raw)*(Γᵀ*chronologicalMatrix raw)ᵀ)*ᵥe)=_
  rw [chronological_projected_gram]
  have he:=actual_matrix_gram_energy (Γᵀ*raw) (WithLp.toLp 2 e)
  change e ⬝ᵥ(((Γᵀ*raw)*(Γᵀ*raw)ᵀ)*ᵥe)=‖WithLp.toLp 2 ((Γᵀ*raw)ᵀ*ᵥe)‖^2 at he
  rw [he,Matrix.transpose_mul,Matrix.transpose_transpose,←Matrix.mulVec_mulVec,hg]
  rw [raw_matrix_transpose_parameter]
  have hp : -(outputIncrement p x.1)*(D*Bc+Polynomial.ofFn q x.2)+
      Polynomial.ofFn q x.2*(1+D*Ac+outputIncrement p x.1-1)=
      -(D*(X*Polynomial.ofFn m (Wᵀ*ᵥ(fun i : Fin m=>e (Fin.castAdd (k+1) i))))):=by
    rw [←hnum]
    ring
  rw [hp,nonconstant_coefficient_neg_norm]
  rfl

/-- The complete actual frozen f^T Q(f)f has uniform positive gain in beta; weak error cancels exactly and no small ball or c0 enters the constants. -/
theorem source_actual_frozen_residual_gain (p q m k : ℕ) (D Ac Bc : ℝ[X])
    (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p)
    (hB : Bc.natDegree+k<q) (hsize : m+k+1=p+q)
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ)))
    (hS : (numeratorCoefficientMap p q m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) :
    ∃c C : ℝ,0<c ∧ 0<C ∧ ∀e : Vec (m+(k+1)),
    let T:=sourceFiniteParameterMap p q m k Ac Bc S W
    let CC:=frozenComparisonNoise p q (m+(k+1)) (1+D*Ac) (D*Bc) T e
    let β:=WithLp.toLp 2 (fun i : Fin m=>e (Fin.castAdd (k+1) i))
    c*‖β‖^2≤e ⬝ᵥ((CC*CCᵀ)*ᵥe) ∧ e ⬝ᵥ((CC*CCᵀ)*ᵥe)≤C*‖β‖^2 := by
  let N : EuclideanSpace ℝ (Fin m)→ₗ[ℝ] EuclideanSpace ℝ (Fin m):=Matrix.toEuclideanLin Wᵀ
  have hN : Function.Injective N:=by
    intro x y hxy
    have hh:=congrArg WithLp.ofLp hxy
    change Wᵀ*ᵥWithLp.ofLp x=Wᵀ*ᵥWithLp.ofLp y at hh
    have hWt : IsUnit Wᵀ:=by
      apply (Matrix.isUnit_iff_isUnit_det _).mpr
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hW
    apply WithLp.ofLp_injective
    exact Matrix.mulVec_injective_of_isUnit hWt hh
  let dv:=coefficientVector (k+1) D
  have hvp : finitePolynomial dv=D:=source_filter_coefficient_vector k D hDdeg
  have hdv : dv≠0:=by intro hh;apply hD;rw [←hvp,hh];simp [finitePolynomial]
  obtain ⟨c,C,hc,hC,hgain⟩:=short_nonconstant_residual_gain N hN dv hdv
  refine ⟨c,C,hc,hC,?_⟩
  intro e
  dsimp only
  rw [source_actual_frozen_residual_covariance p q m k D Ac Bc hAc hA hB hsize S hS W e]
  have hh:=hgain (WithLp.toLp 2 (fun i : Fin m=>e (Fin.castAdd (k+1) i)))
  rw [hvp] at hh
  have hi : m+k=p+q-1:=by omega
  rw [hi] at hh
  exact hh

end GramCov.RecordMeasure
