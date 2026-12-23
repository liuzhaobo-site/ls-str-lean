import Paper.SourceRegressorApplication
import Paper.BurstRecordExtraState
import Paper.InitialEnergy
import Paper.BlockProjection
set_option autoImplicit false
namespace GramCov.RecordMeasure
open Polynomial Matrix GramCov.SourceWeak Paper002 Paper002.Moment GramCov.FrozenTracking GramCov.GrowthState
open scoped BigOperators
open Paper002.Moment.BurstWindow GramCov.LocalEnergy

/-- Physical history is retained inside the same complete state, including at original time zero. -/
theorem physical_history_le_full_expanded (p q m k a : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (P : Fin m→ℝ[X]) (cP : Fin m→ℕ→ℝ)
    (F : GramCov.RLS.Mat m) (c : GramCov.RLS.Vec m)
    (Vk : Matrix (Fin (p+(q+1))) (Fin a) ℝ) (s₀ : ClosedState p q) (ref w : ℕ→ℝ) (N : ℕ) :
    ‖WithLp.toLp 2 (physicalHistory p q (Paper002.closedRun p q truth s₀ ref w N))‖^2≤
      ‖WithLp.toLp 2 (actualFullExpandedState p q m k a truth Ac Bc P cP F c Vk s₀ ref w N)‖^2 := by
  rw [actual_full_expanded_state_blocks,GramCov.euclidean_sum_norm_sq]
  have hh : ‖WithLp.toLp 2 (physicalHistory p q (Paper002.closedRun p q truth s₀ ref w N))‖^2=
      ‖WithLp.toLp 2 (Sum.elim (fun i : Fin p=>(Paper002.closedRun p q truth s₀ ref w N).2.1 i) (fun i : Fin q=>(Paper002.closedRun p q truth s₀ ref w N).2.2 i))‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,GramCov.euclidean_sum_norm_sq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [physicalHistory,PiLp.toLp_apply,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Real.norm_eq_abs,sq_abs]
  rw [hh]
  apply le_add_of_nonneg_right
  exact sq_nonneg _

/-- Original B.2 regressor decomposition (formula number B.2), its actual full-state initial cost, and the original B.3 envelopes. -/
theorem source_regressor_decomposition_complete (p q r k : ℕ) (truth : Paper002.Vec (p+(q+1)))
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
    ∀ (a : ℕ) (P : Fin (r+1)→ℝ[X]) (cP : Fin (r+1)→ℕ→ℝ)
      (Vk : Matrix (Fin (p+(q+1))) (Fin a) ℝ),
    ∃ C : ℝ,0≤C ∧ ∀ (s₀ : Paper002.ClosedState p q) (ref w : ℕ → ℝ) (H : ℝ) (T : ℕ),
      let z:=fun n=>linearNoiseRun F c (fun j (_ : Unit)=>w j) n ()
      let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth ref 0 n) (ref n)
      let d:=fun n=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ ref w n-
        (Fin.append (z n) (0:Fin (k+1) → ℝ)+φr n)
      let Mstar:=‖WithLp.toLp 2 (actualFullExpandedState p q (r+1) k a truth Ac Bc P cP F c Vk s₀ ref w 0)‖
      let ES:=strongEmbedding (r+1) (k+1)
      let M0:=Γᵀ*s₀.1.2*Γ
      let A:=initialReferenceEnvelope M0 (ES*ESᵀ) φr T
      let Benv:=A+Real.log (1+(T:ℝ)/H) • (1-ES*ESᵀ)
      (∀n,Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ ref w n=Fin.append (z n) 0+φr n+d n) ∧
      Benv=M0+(T:ℝ) • (ES*ESᵀ)+∑n∈Finset.range T,Matrix.vecMulVec (φr n) (φr n)+Real.log (1+(T:ℝ)/H) • (1-ES*ESᵀ) ∧
      (∑ n∈Finset.range T,coordinateSquare (d n))≤
        C*(Mstar^2+
          ∑ n∈Finset.range T,(Paper002.closedResidual p q truth s₀ ref w n)^2) := by
  dsimp only
  intro a P cP Vk
  obtain ⟨C,hC,hbound⟩:=source_actual_regressor_error p q r k truth D Ac Bc B hp hmodelA hmodelB hFB hmin hb hAc hA hB hsize S hS W hW
  refine ⟨C,hC,?_⟩
  intro s₀ ref w H T
  refine ⟨?_,?_,?_⟩
  · intro n
    abel
  · rfl
  · have hh:=hbound s₀ ref w T
    have hi:=physical_history_le_full_expanded p q (r+1) k a truth Ac Bc P cP
      (CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix (Polynomial.toFn (r+1) Bc)))
      ((-W)*ᵥCanonicalNoise.inputImpulse (Polynomial.toFn (r+1) Bc)) Vk s₀ ref w 0
    simp only [Paper002.closedRun] at hi
    exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add_right hi _) hC)

end GramCov.RecordMeasure
