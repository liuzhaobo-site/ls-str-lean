import Paper.SourceActualRestartInverseRows
import Paper.BurstRecordExtraState

set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators
open Paper002.Moment.BurstWindow

/-- At every fixed global restart, the actual expanded state and unchanged original prior supply the B.3 inverse on its original record entry event. No inverse estimate is an input. -/
theorem source_global_record_inverse_with_rows_on_entry (p q a k : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc B : ℝ[X]) (hp : 1≤p)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc) (hFB : B=D*Bc)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z B≠0) (hb : truth (Fin.natAdd p 0)≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (hsize : (a+1)+k+1=p+(q+1))
    (S : (Fin (a+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) (a+1) Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W)
    (hbij : Function.Bijective (actualParameterMap p (q+1) (a+1) k Ac Bc S W))
    (s_init : Paper002.ClosedState p q) (hI : s_init.1.2.PosDef) (Ybound : ℝ) (hYbound : 0≤Ybound) :
    let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
    let ES:=strongEmbedding (a+1) (k+1)
    let P:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
    let ef : Fin (a+1)⊕Fin (k+1)≃Fin ((a+1)+(k+1)):=finSumFinEquiv
    let originalPrior:=Matrix.reindex ef.symm ef.symm (Γᵀ*s_init.1.2*Γ)
    let F:=sourceNoiseMatrix (a+1) Bc W
    let c:=sourceNoiseImpulse (a+1) Bc W
    ∃cP : Fin (a+1)→ℕ→ℝ,∃K Cb ρ : ℝ,
      0≤K ∧ 0≤Cb ∧ 0<ρ ∧ ρ<1 ∧
      (∀i,Summable (fun n=>|cP i n|)) ∧ (∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(P i:PowerSeries ℝ)) ∧
      ∀(Ω : Type*)(rglobal wglobal : ℕ→Ω→ℝ),
      ∃ξ : ℕ→Ω→Vec (a+1),∃Cξ : Ω→ℝ,(∀ω,0≤Cξ ω) ∧
      (∀n ω,‖WithLp.toLp 2 (ξ n ω)‖≤Cξ ω*ρ^n) ∧
      (∀n : ℕ,∀ω,∀i : Fin (a+1),
        (Γᵀ*ᵥPaper002.closedTrajectory p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω) n) (Fin.castAdd (k+1) i)=
        linearNoiseRun F c (fun j (_ : Unit)=>wglobal j ω) n () i+
        preservedResponse (-(k:ℤ)) (polynomialFilter Bc (actualInputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))-
          polynomialFilter Ac (actualOutputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω))) (cP i) (n:ℤ)+ξ n ω i) ∧
      ∀(N : ℕ)(Entry : Set Ω)(L V H : Ω→ℝ)(ζ K0 : ℝ)(kernelDim : ℕ)
        (Vk : Matrix (Fin (p+(q+1))) (Fin kernelDim) ℝ),
      let s₀:=fun ω=>Paper002.closedRun p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω) N
      let r:=fun j ω=>rglobal (N+j) ω
      let Y:=fun ω=>actualOutputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω)
      let U:=fun ω=>actualInputSignal p q truth s_init (fun j=>rglobal j ω) (fun j=>wglobal j ω)
      let qsig:=fun ω=>polynomialFilter Bc (U ω)-polynomialFilter Ac (Y ω)
      let aN:=fun ω=>actualFullExpandedState p q (a+1) k kernelDim truth Ac Bc P cP F c Vk s_init
        (fun j=>rglobal j ω) (fun j=>wglobal j ω) N
      let Z:=fun ω=>originalPrior.toBlocks₁₂+∑n∈Finset.range N,Matrix.vecMulVec
        (linearNoiseRun F c (fun j (_ : Unit)=>wglobal j ω) n ()+ξ n ω)
        (fun i : Fin (k+1)=>qsig ω ((n:ℤ)-(i:ℤ)))
      let rr:=fun t ω=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun j=>r j ω) 0 t) (r t ω)
      (∀j ω,ω∈Entry→|r j ω|≤Ybound)→ζ≤1/(2*(Cb+1))→
      (∀ω∈Entry,0<L ω ∧ 0≤V ω ∧ 0≤H ω)→
      (∀ω∈Entry,∀x : Vec ((a+1)+(k+1)),L ω*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ((Γᵀ*(s₀ ω).1.2*Γ)*ᵥx))→
      (∀ω∈Entry,(V ω+‖WithLp.toLp 2 (aN ω)‖^2+1+Real.log (1+H ω/L ω))/L ω≤ζ)→
      (∀ω∈Entry,‖euclideanOperator (Z ω)‖≤K0*L ω)→
      ∀ω∈Entry,∀t : ℕ,∀ell : ℝ,0≤ell→
        ‖euclideanOperator (ESᵀ*(GramCov.initialReferenceEnvelope (Γᵀ*(s₀ ω).1.2*Γ) (ES*ESᵀ)
          (fun j=>rr j ω) t+ell • (1-ES*ESᵀ))⁻¹)‖≤(K+K0)/(L ω+t) := by
  dsimp only
  obtain ⟨cP,K,Cb,ρ,hK,hCb,hρ,hρ1,hcs,hcP,happly⟩:=source_actual_global_restart_inverse_with_rows p q a k truth D Ac Bc B
    hp hmodelA hmodelB hFB hmin hb hAc hA hB hsize S hS W hW hbij s_init hI Ybound hYbound
  refine ⟨cP,K,Cb,ρ,hK,hCb,hρ,hρ1,hcs,hcP,?_⟩
  intro Ω rg wg
  have hpaths (ω : Ω):=happly (fun j=>rg j ω) (fun j=>wg j ω)
  choose ξ Cξ hCξ hξ hrows hinverse using hpaths
  refine ⟨fun n ω=>ξ ω n,Cξ,hCξ,(fun n ω=>hξ ω n),(fun n ω=>hrows ω n),?_⟩
  intro N Entry L V H ζ K0 kernelDim Vk
  dsimp only
  intro hr hζ hpositive hprior hentry hZ ω hω t ell hell
  have hextra:=actual_full_record_extra_norm p q (a+1) k kernelDim truth Ac Bc
    (sourceWhitenedTransferNumerator p (q+1) (a+1) D S W) cP
    (sourceNoiseMatrix (a+1) Bc W) (sourceNoiseImpulse (a+1) Bc W) Vk s_init (fun j=>rg j ω) (fun j=>wg j ω) N
  exact hinverse ω (fun j=>rg (N+j) ω) (fun j=>hr j ω hω) N (L ω) (V ω) (H ω) ζ K0 _
    (actualExpandedExtraFinState p q (a+1) kernelDim truth (sourceNoiseMatrix (a+1) Bc W)
      (sourceNoiseImpulse (a+1) Bc W) Vk s_init (fun j=>rg j ω) (fun j=>wg j ω) N)
    (hpositive ω hω).1 (hpositive ω hω).2.1 (hpositive ω hω).2.2 hζ (hprior ω hω)
    (by rw [hextra];exact hentry ω hω) (hZ ω hω) t ell hell

end GramCov.RecordMeasure
