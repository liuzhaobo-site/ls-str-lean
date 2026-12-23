import Paper.SourceReferenceGram

set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators

/-- Bounded varying annihilator taps turn the actual B.2 filtered Gram into a lower bound on the actual observed information; the filter bound is constructed from the actual coefficient ball. -/
theorem source_actual_joint_information (p q d : ℕ) (A B : ℝ[X])
    (hA : (A-1).natDegree≤p) (hB : B.natDegree<q)
    (T : Vec d→ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ))) (δ : ℝ) (hδ : 0≤δ) :
    ∃Cf : ℝ,0<Cf ∧ ∀(e : ℕ→Vec d)(Y U R : Signal)(edge N : ℕ)(cComp E : ℝ),
      let Γ:=LinearMap.toMatrix' ((signedParameterEquiv p q).toLinearMap.comp T)
      let obs:=fun n : ℕ=>Γᵀ*ᵥsignalRegressor p q Y U (n:ℤ)
      let mref:=fun t=>frozenComparisonReference p q d A B T R (t:ℤ)
      let CC:=fun t=>frozenComparisonNoise p q d A B T (e (t-(p+q-1)))
      let ζ:=fun t=>actualAnnihilatorRemainderPair p q d A B T e Y U R t
      let Eprime:=E/2+∑t∈Finset.Ico edge N,((ζ t).2^2+∑i : Fin d,(ζ t).1 i^2)
      p+q-1≤edge→(∀j<N,‖WithLp.toLp 2 (e j)‖≤δ)→
      actualJointPrincipalStatement p q d A B T e Y U R cComp E edge N→
      ∀x : Vec d,(cComp/2)*(∑t∈Finset.Ico edge N,((x ⬝ᵥmref t)^2+x ⬝ᵥ((CC t*(CC t)ᵀ)*ᵥx)))-
        Eprime*‖WithLp.toLp 2 x‖^2≤Cf*(∑j∈Finset.range N,(x ⬝ᵥobs j)^2) := by
  let TE : EuclideanSpace ℝ (Fin d)→ₗ[ℝ] ((Fin p→ℝ)×(Fin q→ℝ)):=
    T.comp (WithLp.linearEquiv 2 ℝ (Fin d→ℝ)).toLinearMap
  obtain ⟨M,hM,hcoeff⟩:=actual_annihilator_coefficients_uniform (p+q-1) p q A B TE δ hδ
  let Cf:=((p+q-1+1:ℕ):ℝ)*M^2
  refine ⟨Cf,by dsimp only [Cf];positivity,?_⟩
  intro e Y U R edge N cComp E
  dsimp only
  intro hedge hsmall hjoint x
  let Γ:=LinearMap.toMatrix' ((signedParameterEquiv p q).toLinearMap.comp T)
  let obs:=fun n : ℕ=>Γᵀ*ᵥsignalRegressor p q Y U (n:ℤ)
  let f:=fun n : ℤ=>x ⬝ᵥ(Γᵀ*ᵥsignalRegressor p q Y U n)
  have hfilter:=varying_polynomial_filter_energy (p+q-1) edge N hedge
    (actualFrozenAnnihilator p q d A B T e) (fun j=>x ⬝ᵥobs j) f (fun _=>rfl) M hM.le
    (fun t ht=>actual_annihilator_degree p q A B hA hB (T (e (t-(p+q-1)))))
    (fun t ht=>hcoeff (WithLp.toLp 2 (e (t-(p+q-1))))
      (hsmall _ (by have hh:=Finset.mem_Ico.mp ht;omega)))
  have hpair (t : ℕ) : x ⬝ᵥactualFilteredCoordinate p q d A B T e Y U t=
      polynomialFilter (actualFrozenAnnihilator p q d A B T e t) f (t:ℤ):=
    (congrFun (finite_linear_filter (actualFrozenAnnihilator p q d A B T e t) x
      (fun i n=>(Γᵀ*ᵥsignalRegressor p q Y U n) i)) (t:ℤ)).symm
  have hj:=hjoint.1 x
  simp_rw [hpair] at hj
  have hn : (∑i : Fin d,x i^2)=‖WithLp.toLp 2 x‖^2:=by
    rw [←coordinate_square_euclidean]
    rfl
  rw [hn] at hj
  exact hj.trans hfilter

end GramCov.RecordMeasure
