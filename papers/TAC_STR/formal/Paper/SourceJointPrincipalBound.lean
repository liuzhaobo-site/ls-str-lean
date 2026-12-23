import Paper.SourceAnnihilatorCompatibility
set_option autoImplicit false
set_option maxHeartbeats 7000000
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem source_actual_joint_principal_common_bound (p q m k : ℕ) (D Ac Bc : ℝ[X]) (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id) (W : GramCov.RLS.Mat m) (hW : IsUnit W)
    (cjoint : ℝ) (hcjoint : 0<cjoint) :
    let T:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
    ∃cg : ℝ,0<cg ∧ ∀(e : ℕ→Coordinates m (k+1)) (Y U R : Signal) (N : ℕ) (E EL : ℝ),
      let ev:=fun j=>coordinateVector (e j)
      let edge:=2*(p+(q+1))
      let b:=p+(q+1)-1
      let zeta:=actualAnnihilatorRemainderPair p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T ev Y U R
      let ref:=fun t=>frozenComparisonReference p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T R (t:ℤ)
      let C:=fun t=>frozenComparisonNoise p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T (ev (t-b))
      actualJointPrincipalStatement p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T ev Y U R cjoint E edge N→
      E/2+(∑t∈Finset.Ico edge N,((zeta t).2^2+∑i,(zeta t).1 i^2))≤EL→
      (∀x : Vec (m+(k+1)),(cjoint/2)*(∑t∈Finset.Ico edge N,((x ⬝ᵥref t)^2+x ⬝ᵥ((C t*(C t)ᵀ)*ᵥx)))-EL*coordinateSquare x≤
        ∑t∈Finset.Ico edge N,(x ⬝ᵥactualFilteredCoordinate p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T ev Y U t)^2) ∧
      cg*(∑t∈Finset.Ico edge N,‖(e (t-b)).1‖^2)-EL≤
        ∑t∈Finset.Ico edge N,(actualFilteredResidual p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T ev Y U R t)^2 := by
  dsimp only
  let T:=sourceAnnihilatorParameterMap p q m k Ac Bc S W
  obtain ⟨cr,Cr,hcr,hCr,hGain⟩:=GramCov.RecordMeasure.source_actual_frozen_residual_gain p (q+1) m k D Ac Bc hD hDdeg hAc hA hB hsize S hS W hW
  refine ⟨cjoint*cr/2,by positivity,?_⟩
  intro e Y U R N E EL
  intro hJoint hEL
  constructor
  · intro x
    have hx:=hJoint.1 x
    have hs : 0≤coordinateSquare x:=Finset.sum_nonneg (fun i hi=>sq_nonneg _)
    have hh:=mul_le_mul_of_nonneg_right hEL hs
    dsimp only [actualJointPrincipalStatement] at hx
    dsimp only [coordinateSquare] at hh ⊢
    nlinarith only [hx,hh]
  · have hsum : cr*(∑t∈Finset.Ico (2*(p+(q+1))) N,‖(e (t-(p+(q+1)-1))).1‖^2)≤
        ∑t∈Finset.Ico (2*(p+(q+1))) N,
          ((coordinateVector (e (t-(p+(q+1)-1))) ⬝ᵥfrozenComparisonReference p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T R (t:ℤ))^2+
            coordinateVector (e (t-(p+(q+1)-1))) ⬝ᵥ
              ((frozenComparisonNoise p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T (coordinateVector (e (t-(p+(q+1)-1))))*
                (frozenComparisonNoise p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T (coordinateVector (e (t-(p+(q+1)-1)))))ᵀ)*ᵥcoordinateVector (e (t-(p+(q+1)-1))))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t ht
      have hh:=(hGain (coordinateVector (e (t-(p+(q+1)-1))))).1
      have hβ : WithLp.toLp 2 (fun i : Fin m=>coordinateVector (e (t-(p+(q+1)-1))) (Fin.castAdd (k+1) i))=(e (t-(p+(q+1)-1))).1:=by ext i;simp [coordinateVector]
      rw [hβ] at hh
      exact hh.trans (le_add_of_nonneg_left (sq_nonneg _))
    have hm:=mul_le_mul_of_nonneg_left hsum (show 0≤cjoint/2 by positivity)
    have hres:=hJoint.2
    nlinarith only [hm,hres,hEL]
end GramCov.LocalEnergy
