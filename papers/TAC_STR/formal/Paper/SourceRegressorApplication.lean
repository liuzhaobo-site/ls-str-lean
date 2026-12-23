import Paper.SourceNoiseState
set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix GramCov.SourceWeak Paper002 Paper002.Moment GramCov.FrozenTracking GramCov.GrowthState
open scoped BigOperators
open Paper002.Moment.BurstWindow

/-- Original B.2 for the actual closed loop, actual normalized Gamma, actual reference, and the same canonical stable noise state. -/
theorem source_actual_regressor_error (p q r k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (D Ac Bc B : ℝ[X]) (hp : 1≤p)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc) (hFB : B=D*Bc)
    (hmin : ∀ z : ℂ,‖z‖≤1 → Polynomial.aeval z B≠0)
    (hb : truth (Fin.natAdd p 0)≠0) (hAc : Ac.coeff 0=0)
    (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (hsize : (r+1)+k+1=p+(q+1))
    (S : (Fin (r+1) → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) (r+1) Ac Bc).comp S=LinearMap.id)
    (W : Matrix (Fin (r+1)) (Fin (r+1)) ℝ) (hW : IsUnit W) :
    let Γ:=GramCov.LocalEnergy.sourceCoordinateMatrix p q (r+1) k Ac Bc S W
    let b:=Polynomial.toFn (r+1) Bc
    let F:=CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix b)
    let c:=(-W)*ᵥCanonicalNoise.inputImpulse b
    ∃ C : ℝ,0≤C ∧ ∀ (s₀ : Paper002.ClosedState p q) (ref w : ℕ → ℝ) (T : ℕ),
      let z:=fun n=>linearNoiseRun F c (fun j (_ : Unit)=>w j) n ()
      let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth ref 0 n) (ref n)
      let d:=fun n=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ ref w n-
        (Fin.append (z n) (0:Fin (k+1) → ℝ)+φr n)
      (∑ n∈Finset.range T,coordinateSquare (d n))≤
        C*(‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2+
          ∑ n∈Finset.range T,(Paper002.closedResidual p q truth s₀ ref w n)^2) := by
  dsimp only
  have hstable : ∀ z : ℂ,‖z‖≤1 →
      ((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0 := by
    intro z hz
    have hh:=hmin z hz
    rw [hFB,←hmodelB,input_polynomial_ofFn] at hh
    rw [Polynomial.eval_map]
    simpa only [Polynomial.aeval_def,trueInputCoefficients] using hh
  obtain ⟨C,hC,hbound⟩:=source_closed_projected_error_energy p q ((r+1)+(k+1)) truth hstable hb
    (GramCov.LocalEnergy.sourceCoordinateMatrix p q (r+1) k Ac Bc S W)
  refine ⟨C,hC,?_⟩
  intro s₀ ref w T
  have hh:=hbound s₀ ref w T
  dsimp only at hh
  simp_rw [Matrix.mulVec_sub,
    actual_true_noise_physical_coordinates p q r k truth D Ac Bc B hp hmodelA hmodelB hFB hmin hb hAc hA hB hsize S hS W hW] at hh
  have hrow (n : ℕ) :
      (GramCov.LocalEnergy.sourceCoordinateMatrix p q (r+1) k Ac Bc S W)ᵀ*ᵥPaper002.closedTrajectory p q truth s₀ ref w n-
        (Fin.append (linearNoiseRun
          (CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix (Polynomial.toFn (r+1) Bc)))
          ((-W)*ᵥCanonicalNoise.inputImpulse (Polynomial.toFn (r+1) Bc)) (fun j (_ : Unit)=>w j) n ())
          (0:Fin (k+1) → ℝ)+
          (GramCov.LocalEnergy.sourceCoordinateMatrix p q (r+1) k Ac Bc S W)ᵀ*ᵥ
            Paper002.closedPhi p q (fixedStateRun p q truth truth ref 0 n) (ref n))=
      (GramCov.LocalEnergy.sourceCoordinateMatrix p q (r+1) k Ac Bc S W)ᵀ*ᵥPaper002.closedTrajectory p q truth s₀ ref w n-
        (GramCov.LocalEnergy.sourceCoordinateMatrix p q (r+1) k Ac Bc S W)ᵀ*ᵥ
          Paper002.closedPhi p q (fixedStateRun p q truth truth ref 0 n) (ref n)-
        Fin.append (linearNoiseRun
          (CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix (Polynomial.toFn (r+1) Bc)))
          ((-W)*ᵥCanonicalNoise.inputImpulse (Polynomial.toFn (r+1) Bc)) (fun j (_ : Unit)=>w j) n ())
          (0:Fin (k+1) → ℝ) := by abel
  simp_rw [hrow]
  exact hh

end GramCov.RecordMeasure
