import Paper.SourceGlobalRecord
import Paper.SourceRestartInverseRows
import LegacyPaper002.BurstKernelTransfer

set_option autoImplicit false
set_option maxHeartbeats 9500000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators
open Paper002.Moment.BurstWindow

/-- The original global closed loop supplies A.5 at every restart: the fixed original prior is retained, and the entry ratio yields the inverse bound internally. -/
theorem source_actual_global_restart_inverse_with_rows (p q a k : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc B : ℝ[X]) (hp : 1≤p)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc) (hFB : B=D*Bc)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z B≠0) (hb : truth (Fin.natAdd p 0)≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (hsize : (a+1)+k+1=p+(q+1))
    (S : (Fin (a+1) → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) (a+1) Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W)
    (hbij : Function.Bijective (actualParameterMap p (q+1) (a+1) k Ac Bc S W))
    (s_init : Paper002.ClosedState p q) (hI : s_init.1.2.PosDef) (Ybound : ℝ) (hYbound : 0≤Ybound) :
    let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
    let E:=strongEmbedding (a+1) (k+1)
    let P:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
    let ef : Fin (a+1)⊕Fin (k+1)≃Fin ((a+1)+(k+1)):=finSumFinEquiv
    let originalPrior:=Matrix.reindex ef.symm ef.symm (Γᵀ*s_init.1.2*Γ)
    let F:=sourceNoiseMatrix (a+1) Bc W
    let c:=sourceNoiseImpulse (a+1) Bc W
    ∃cP : Fin (a+1)→ℕ→ℝ,∃K Cb ρ : ℝ,
    0≤K ∧ 0≤Cb ∧ 0<ρ ∧ ρ<1 ∧
    (∀i,Summable (fun n=>|cP i n|)) ∧ (∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(P i:PowerSeries ℝ)) ∧
    ∀(r_global w_global : ℕ→ℝ),
    let Y:=actualOutputSignal p q truth s_init r_global w_global
    let U:=actualInputSignal p q truth s_init r_global w_global
    ∃ξ : ℕ→Vec (a+1),∃Cξ : ℝ,0≤Cξ ∧ (∀n,‖WithLp.toLp 2 (ξ n)‖≤Cξ*ρ^n) ∧
    (∀n : ℕ,∀i : Fin (a+1),(Γᵀ*ᵥPaper002.closedTrajectory p q truth s_init r_global w_global n) (Fin.castAdd (k+1) i)=
      linearNoiseRun F c (fun j (_ : Unit)=>w_global j) n () i+
      preservedResponse (-(k:ℤ)) (polynomialFilter Bc U-polynomialFilter Ac Y) (cP i) (n:ℤ)+ξ n i) ∧
    ∀(r : ℕ→ℝ),(∀j,|r j|≤Ybound)→∀(N : ℕ) (L V H ζ K0 : ℝ) (b : ℕ) (extra : Fin b→ℝ),
    let s₀:=Paper002.closedRun p q truth s_init r_global w_global N
    let qsig:=polynomialFilter Bc U-polynomialFilter Ac Y
    let Z:=originalPrior.toBlocks₁₂+∑n∈Finset.range N,Matrix.vecMulVec
      (linearNoiseRun F c (fun j (_ : Unit)=>w_global j) n ()+ξ n)
      (fun i : Fin (k+1)=>qsig ((n:ℤ)-(i:ℤ)))
    let rr:=fun t=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 t) (r t)
    0<L→0≤V→0≤H→ζ≤1/(2*(Cb+1))→
    (∀x : Vec ((a+1)+(k+1)),L*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ((Γᵀ*s₀.1.2*Γ)*ᵥx))→
    (V+‖WithLp.toLp 2 (Sum.elim extra (actualRecordState P Bc k (-(k:ℤ)) (N:ℤ) qsig cP))‖^2+
      1+Real.log (1+H/L))/L≤ζ→
    ‖euclideanOperator Z‖≤K0*L→
    ∀T : ℕ,∀ell : ℝ,0≤ell→
      ‖euclideanOperator (Eᵀ*(GramCov.initialReferenceEnvelope (Γᵀ*s₀.1.2*Γ) (E*Eᵀ) rr T+ell • (1-E*Eᵀ))⁻¹)‖≤
        (K+K0)/(L+T) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
  let ef : Fin (a+1)⊕Fin (k+1)≃Fin ((a+1)+(k+1)):=finSumFinEquiv
  let originalPrior:=Matrix.reindex ef.symm ef.symm (Γᵀ*s_init.1.2*Γ)
  let qinit:=polynomialFilter Bc (actualInputSignal p q truth s_init 0 0)-
    polynomialFilter Ac (actualOutputSignal p q truth s_init 0 0)
  have hprior : originalPrior.PosDef:=reindexed_positive_definite ef.symm _
    (rectangular_congruence_positive Γ s_init.1.2 hI (source_coordinate_bijective p q (a+1) k Ac Bc S W hbij).1)
  obtain ⟨cP,K,Cb,ρ,hK,hCb,hρ,hρ1,hcs,hcP,happly⟩:=source_record_reference_restart_inverse_with_rows p q a k truth D Ac Bc B
    hp hmodelA hmodelB hFB hmin hb hAc hA hB hsize S hS W hW originalPrior hprior qinit Ybound hYbound
  refine ⟨cP,K,Cb,ρ,hK,hCb,hρ,hρ1,hcs,hcP,?_⟩
  intro rg wg
  let Y:=actualOutputSignal p q truth s_init rg wg
  let U:=actualInputSignal p q truth s_init rg wg
  have hpactual (n : ℕ) : polynomialFilter (1+D*Ac) Y (n:ℤ)=polynomialFilter (D*Bc) U (n:ℤ)+actualNoiseSignal wg (n:ℤ):=by
    have hh:=actual_signal_plant_equation p q truth s_init rg wg n
    simpa only [hmodelA,hmodelB] using hh
  obtain ⟨ξ,Cξ,hCξ,hξ,hrows,hinverse⟩:=happly Y U (actualNoiseSignal wg) hpactual
    (fun t ht=>source_original_weak_history p q truth s_init Ac Bc rg wg t ht)
  refine ⟨ξ,Cξ,hCξ,hξ,?_,?_⟩
  · intro n i
    have he:=source_actual_regressor_coordinate_reindex p q (a+1) k truth Ac Bc S W s_init rg wg n
    dsimp only at he
    rw [he]
    simpa only [finSumFinEquiv_symm_apply_castAdd] using hrows n i
  intro r hr N L V H ζ K0 b extra
  intro hL hV hH hζ hactualLower hentry hZ T ell hell
  let Γs:=LinearMap.toMatrix' ((fullCoordinateMap p (q+1) (a+1) k Ac Bc S).comp
    (Matrix.toLin' (strongWhiteningBlock (a+1) (k+1) W)))
  let obs:=fun n : ℕ=>Γsᵀ*ᵥsignalRegressor p (q+1) Y U (n:ℤ)
  let M0:=originalPrior+∑n∈Finset.range N,Matrix.vecMulVec (obs n) (obs n)
  have hinfo : Matrix.reindex ef ef M0=Γᵀ*(Paper002.closedRun p q truth s_init rg wg N).1.2*Γ:=
    source_original_prior_restart_information p q (a+1) k truth Ac Bc S W s_init rg wg N
  have hlower : ∀x : Vec ((a+1)+(k+1)),L*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ((Matrix.reindex ef ef M0)*ᵥx):=by
    rw [hinfo]
    exact hactualLower
  have hsl:=reindexed_quadratic_lower ef.symm (Matrix.reindex ef ef M0) L hlower
  have hback : Matrix.reindex ef.symm ef.symm (Matrix.reindex ef ef M0)=M0:=by
    ext i j
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,Equiv.symm_apply_apply]
  rw [hback] at hsl
  have hMpos : M0.PosSemidef:=hprior.posSemidef.add (GramCov.reference_sum_positive obs N)
  have hscalar : (L • (1:Matrix (Fin (a+1)⊕Fin (k+1)) (Fin (a+1)⊕Fin (k+1)) ℝ)).IsHermitian:=by
    ext i j
    simp [Matrix.conjTranspose,Matrix.smul_apply,Matrix.one_apply,eq_comm]
  have hM : (M0-L • (1:Matrix (Fin (a+1)⊕Fin (k+1)) (Fin (a+1)⊕Fin (k+1)) ℝ)).PosSemidef:=by
    refine ⟨hMpos.1.sub hscalar,?_⟩
    intro x
    simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    have hh:=hsl x
    have hnorm : ‖WithLp.toLp 2 x‖^2=x ⬝ᵥx:=by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,dotProduct]
      simp only [pow_two]
    rw [hnorm] at hh
    linarith only [hh]
  have hh:=hinverse r hr N L V H ζ K0 b extra hL hV hH hζ hM hentry hZ T ell hell
  rw [hinfo] at hh
  exact hh

end GramCov.RecordMeasure
