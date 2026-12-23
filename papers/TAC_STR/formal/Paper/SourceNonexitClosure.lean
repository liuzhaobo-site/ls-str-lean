import Paper.SourceNonexitNormal
import Paper.ReferenceClock

set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Polynomial Paper002 Paper002.Moment
open GramCov.SourceWeak GramCov.FrozenTracking GramCov.FrozenDerivative GramCov.LocalEnergy
open scoped BigOperators
namespace GramCov.Nonexit

-- latex/main.tex:898-915. Comparison and score estimates are independent inputs
-- from B.3 and A.4; this proves their actual infinite-horizon continuation.
theorem source_actual_nonexit_from_stopped_bounds (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (s₀ : Paper002.ClosedState p q) (hI : s₀.1.2.PosDef) (r w : ℕ→ℝ)
    (L H δ c0 c1 : ℝ) (hL : 0<L) (hH : 0<H) (hδ : 0<δ) (hc : c0≤c1)
    (hprior : ∀x : Vec (m+(k+1)),L*coordinateSquare x≤
      x ⬝ᵥ(((sourceCoordinateMatrix p q m k Ac Bc S W)ᵀ*s₀.1.2*sourceCoordinateMatrix p q m k Ac Bc S W)*ᵥx))
    (hentry : Paper002.energy s₀.1.2 (s₀.1.1-truth)/L≤δ^2/16) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let run:=Paper002.closedRun p q truth s₀ r w
    let e:=fun N=>canonicalError p q m k truth (run N).1.1 Ac Bc S W hbij
    let A0:=Γᵀ*s₀.1.2*Γ
    let M:=fun N=>Γᵀ*(run N).1.2*Γ
    let rr:=fun N=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 N) (r N)
    let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
    let B:=referenceEnvelope A0 P rr H
    let score:=fun N=>∑j∈Finset.range N,w j • (Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j)
    (∀N : ℕ,(∀j<N,‖WithLp.toLp 2 (coordinateVector (e j))‖<δ ∧ ∀x : Vec (m+(k+1)),
      c0*(x ⬝ᵥ(B j*ᵥx))≤x ⬝ᵥ(M j*ᵥx))→
      ∀x : Vec (m+(k+1)),c1*(x ⬝ᵥ(B N*ᵥx))≤x ⬝ᵥ(M N*ᵥx))→
    (∀N : ℕ,(∀j<N,‖WithLp.toLp 2 (coordinateVector (e j))‖<δ ∧ ∀x : Vec (m+(k+1)),
      c0*(x ⬝ᵥ(B j*ᵥx))≤x ⬝ᵥ(M j*ᵥx))→
      ‖WithLp.toLp 2 ((M N)⁻¹*ᵥscore N)‖≤δ/2)→
    ∀N : ℕ,‖WithLp.toLp 2 (coordinateVector (e N))‖<δ ∧ ∀x : Vec (m+(k+1)),c1*(x ⬝ᵥ(B N*ᵥx))≤x ⬝ᵥ(M N*ᵥx) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let run:=Paper002.closedRun p q truth s₀ r w
  let e:=fun N=>canonicalError p q m k truth (run N).1.1 Ac Bc S W hbij
  let A0:=Γᵀ*s₀.1.2*Γ
  let M:=fun N=>Γᵀ*(run N).1.2*Γ
  let rr:=fun N=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 N) (r N)
  let E:=strongEmbedding m (k+1)
  let P:=E*Eᵀ
  let B:=referenceEnvelope A0 P rr H
  let score:=fun N=>∑j∈Finset.range N,w j • (Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j)
  intro hcompare hscore
  have hA0 : A0.PosDef:=rectangular_congruence_positive Γ s₀.1.2 hI
    (source_coordinate_bijective p q m k Ac Bc S W hbij).1
  have hPs : Pᵀ=P:=by simp only [P,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hPi : P*P=P:=by
    change (E*Eᵀ)*(E*Eᵀ)=E*Eᵀ
    rw [Matrix.mul_assoc,←Matrix.mul_assoc Eᵀ E Eᵀ,strong_embedding_isometry,Matrix.one_mul]
  have hB (N : ℕ) : (B N).PosDef:=reference_envelope_positive A0 P hA0 hPs hPi rr H hH N
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hp : ∀j<N,‖WithLp.toLp 2 (coordinateVector (e j))‖<δ ∧ ∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(B j*ᵥx))≤x ⬝ᵥ(M j*ᵥx):=by
      intro j hj
      obtain ⟨he,hM⟩:=ih j hj
      refine ⟨he,fun x=>?_⟩
      exact (mul_le_mul_of_nonneg_right hc ((hB j).posSemidef.2 x)).trans (hM x)
    have hm:=hcompare N hp
    have hs:=hscore N hp
    have hn:=source_coordinate_normal_bound p q m k truth Ac Bc S W hbij s₀ hI r w L δ
      hL hδ hprior hentry N
    refine ⟨?_,hm⟩
    change ‖WithLp.toLp 2 (coordinateVector (e N))‖≤δ/4+‖WithLp.toLp 2 ((M N)⁻¹*ᵥscore N)‖ at hn
    linarith only [hn,hs,hδ]

end GramCov.Nonexit
