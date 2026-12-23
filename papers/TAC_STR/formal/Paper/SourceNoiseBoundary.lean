import Paper.SourceIdealApplication

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators
open Paper002.Moment.BurstWindow

noncomputable def sourceNoiseMatrix (m : ℕ) (Bc : ℝ[X]) (W : GramCov.RLS.Mat m) : GramCov.RLS.Mat m :=
  match m,W with
  | 0,_=>0
  | a+1,U=>CanonicalNoise.conjugateState (-U) (CanonicalNoise.companionMatrix (Polynomial.toFn (a+1) Bc))

noncomputable def sourceNoiseImpulse (m : ℕ) (Bc : ℝ[X]) (W : GramCov.RLS.Mat m) : Vec m :=
  match m,W with
  | 0,_=>0
  | a+1,U=>(-U)*ᵥCanonicalNoise.inputImpulse (Polynomial.toFn (a+1) Bc)

/-- Unified actual zero-state noise coordinates; the original p>=1 local section and its empty-strong boundary use the same state. -/
theorem source_actual_noise_coordinates_all_dimensions (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc B : ℝ[X]) (hp : m=0 ∨ 1≤p)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc) (hFB : B=D*Bc)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z B≠0) (hb : truth (Fin.natAdd p 0)≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (hsize : m+k+1=p+(q+1))
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) (w : ℕ→ℝ) (n : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let z:=linearNoiseRun (sourceNoiseMatrix m Bc W) (sourceNoiseImpulse m Bc W) (fun j (_ : Unit)=>w j) n ()
    Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth 0 w n) 0=Fin.append z (0:Fin (k+1)→ℝ) := by
  cases m with
  | zero=>
    have hh:=actual_zero_strong_noise_regressor p q k truth D Ac Bc B hmodelA hmodelB hFB hmin hb hAc hA hB S W w n
    dsimp only
    have hz : linearNoiseRun (sourceNoiseMatrix 0 Bc W) (sourceNoiseImpulse 0 Bc W) (fun j (_ : Unit)=>w j) n ()=0:=Subsingleton.elim _ _
    rw [hz]
    have ha : (Fin.append (0 : Fin 0→ℝ) (0 : Fin (k+1)→ℝ))=0:=by
      ext i
      refine Fin.addCases (fun j=>Fin.elim0 j) (fun j=>by simp only [Fin.append_right,Pi.zero_apply]) i
    simpa only [ha] using hh
  | succ a=>
    have hp' : 1≤p:=hp.resolve_left (Nat.succ_ne_zero a)
    exact actual_true_noise_physical_coordinates p q a k truth D Ac Bc B hp' hmodelA hmodelB hFB hmin hb hAc hA hB hsize S hS W hW w n

/-- The real raw B.1 deviation equals precisely B.2's actual-minus-ideal d, including m=0. -/
theorem source_actual_deviation_noise_bridge (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc B : ℝ[X]) (hp : m=0 ∨ 1≤p)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc) (hFB : B=D*Bc)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z B≠0) (hb : truth (Fin.natAdd p 0)≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (hsize : m+k+1=p+(q+1))
    (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (n : ℕ) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let E:=strongEmbedding m (k+1)
    let z:=linearNoiseRun (sourceNoiseMatrix m Bc W) (sourceNoiseImpulse m Bc W) (fun j (_ : Unit)=>w j) n ()
    let rr:=Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)
    Γᵀ*ᵥ(Paper002.closedTrajectory p q truth s₀ r w n-
      Paper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)-
      Paper002.closedPhi p q (fixedStateRun p q truth truth 0 w n) 0)=
      Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w n-(E*ᵥz+rr) := by
  dsimp only
  rw [Matrix.mulVec_sub,Matrix.mulVec_sub,
    source_actual_noise_coordinates_all_dimensions p q m k truth D Ac Bc B hp hmodelA hmodelB hFB hmin hb hAc hA hB hsize S hS W hW,
    strong_embedding_action]
  abel

/-- The same unified canonical state is stable under the original local model, with no nonempty-dimension restriction. -/
theorem source_noise_impulse_summable_all_dimensions (p q m k : ℕ) (Bc : ℝ[X])
    (hp : m=0 ∨ 1≤p) (hB : Bc.natDegree+k<q+1) (hsize : m+k+1=p+(q+1))
    (hmin : ∀z : ℂ,‖z‖≤1→(Bc.map Complex.ofRealHom).eval z≠0)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W) :
    ∀i,Summable (fun j=>|(((sourceNoiseMatrix m Bc W)^j)*ᵥsourceNoiseImpulse m Bc W) i|) := by
  cases m with
  | zero=>intro i;exact Fin.elim0 i
  | succ a=>
    have hp' : 1≤p:=hp.resolve_left (Nat.succ_ne_zero a)
    exact source_canonical_noise_summable a Bc (by omega) hmin W hW

end GramCov.RecordMeasure
