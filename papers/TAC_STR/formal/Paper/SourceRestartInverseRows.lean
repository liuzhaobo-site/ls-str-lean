import Paper.SourceNoiseBoundary
import Paper.SourceRecordInverseRows
import Paper.SourceInverseCoordinates

set_option autoImplicit false
set_option maxHeartbeats 7500000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators
open Paper002.Moment.BurstWindow

/-- A.5 in the actual finite coordinate order, with the original fixed prior and observed record, and the real restarted true-controller reference. -/
theorem source_record_reference_restart_inverse_with_rows (p q a k : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc B : ℝ[X]) (hp : 1≤p)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc) (hFB : B=D*Bc)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z B≠0) (hb : truth (Fin.natAdd p 0)≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (hsize : (a+1)+k+1=p+(q+1))
    (S : (Fin (a+1) → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) (a+1) Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W)
    (originalPrior : Matrix (Fin (a+1)⊕Fin (k+1)) (Fin (a+1)⊕Fin (k+1)) ℝ)
    (hprior : originalPrior.PosDef) (qinit : ℤ→ℝ) (Ybound : ℝ) (hYbound : 0≤Ybound) :
    let Γs:=LinearMap.toMatrix' ((fullCoordinateMap p (q+1) (a+1) k Ac Bc S).comp
      (Matrix.toLin' (strongWhiteningBlock (a+1) (k+1) W)))
    let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
    let E:=strongEmbedding (a+1) (k+1)
    let P:=sourceWhitenedTransferNumerator p (q+1) (a+1) D S W
    let F:=sourceNoiseMatrix (a+1) Bc W
    let c:=sourceNoiseImpulse (a+1) Bc W
    ∃cP : Fin (a+1)→ℕ→ℝ,∃K Cb ρ : ℝ,
    0≤K ∧ 0≤Cb ∧ 0<ρ ∧ ρ<1 ∧
    (∀i,Summable (fun n=>|cP i n|)) ∧ (∀i,(Bc:PowerSeries ℝ)*PowerSeries.mk (cP i)=(P i:PowerSeries ℝ)) ∧
    ∀(Y U w : ℤ→ℝ),
    (∀n : ℕ,polynomialFilter (1+D*Ac) Y (n:ℤ)=polynomialFilter (D*Bc) U (n:ℤ)+w (n:ℤ))→
    (∀t : ℤ,t<0→(polynomialFilter Bc U-polynomialFilter Ac Y) t=qinit t)→
    ∃ξ : ℕ→Vec (a+1),∃Cξ : ℝ,0≤Cξ ∧ (∀n,‖WithLp.toLp 2 (ξ n)‖≤Cξ*ρ^n) ∧
    (∀n : ℕ,∀i : Fin (a+1),(Γsᵀ*ᵥsignalRegressor p (q+1) Y U (n:ℤ)) (Sum.inl i)=
      linearNoiseRun F c (fun j (_ : Unit)=>w (j:ℤ)) n () i+
      preservedResponse (-(k:ℤ)) (polynomialFilter Bc U-polynomialFilter Ac Y) (cP i) (n:ℤ)+ξ n i) ∧
    ∀(r : ℕ→ℝ),(∀j,|r j|≤Ybound)→∀(N : ℕ) (L V H ζ K0 : ℝ) (b : ℕ) (extra : Fin b→ℝ),
    let obs:=fun n : ℕ=>Γsᵀ*ᵥsignalRegressor p (q+1) Y U (n:ℤ)
    let M0:=originalPrior+∑n∈Finset.range N,Matrix.vecMulVec (obs n) (obs n)
    let qsig:=polynomialFilter Bc U-polynomialFilter Ac Y
    let Z:=originalPrior.toBlocks₁₂+∑n∈Finset.range N,Matrix.vecMulVec
      (linearNoiseRun F c (fun j (_ : Unit)=>w (j:ℤ)) n ()+ξ n)
      (fun i : Fin (k+1)=>qsig ((n:ℤ)-(i:ℤ)))
    let M0f:=Matrix.reindex (finSumFinEquiv : Fin (a+1)⊕Fin (k+1)≃Fin ((a+1)+(k+1))) finSumFinEquiv M0
    let rr:=fun t=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 t) (r t)
    0<L→0≤V→0≤H→ζ≤1/(2*(Cb+1))→
    (M0-L • (1:Matrix (Fin (a+1)⊕Fin (k+1)) (Fin (a+1)⊕Fin (k+1)) ℝ)).PosSemidef→
    (V+‖WithLp.toLp 2 (Sum.elim extra (actualRecordState P Bc k (-(k:ℤ)) (N:ℤ) qsig cP))‖^2+
      1+Real.log (1+H/L))/L≤ζ→
    ‖euclideanOperator Z‖≤K0*L→
    ∀T : ℕ,∀ell : ℝ,0≤ell→
      ‖euclideanOperator (Eᵀ*(GramCov.initialReferenceEnvelope M0f (E*Eᵀ) rr T+ell • (1-E*Eᵀ))⁻¹)‖≤
        (K+K0)/(L+T) := by
  dsimp only
  let Γs:=LinearMap.toMatrix' ((fullCoordinateMap p (q+1) (a+1) k Ac Bc S).comp
    (Matrix.toLin' (strongWhiteningBlock (a+1) (k+1) W)))
  let Γ:=sourceCoordinateMatrix p q (a+1) k Ac Bc S W
  let E:=strongEmbedding (a+1) (k+1)
  obtain ⟨cP,K,Cb,ρ,hK,hCb,hρ,hρ1,hcs,hcP,happly⟩:=source_actual_record_inverse_with_rows p (q+1) a k D Ac Bc B
    hp hFB hmin hAc hA hB hsize S hS W hW originalPrior hprior qinit Ybound hYbound
  refine ⟨cP,K,Cb,ρ,hK,hCb,hρ,hρ1,hcs,hcP,?_⟩
  intro Y U w hplant hinit
  obtain ⟨ξ,Cξ,hCξ,hξ,hrows,hinverse⟩:=happly Y U w hplant hinit
  refine ⟨ξ,Cξ,hCξ,hξ,hrows,?_⟩
  intro r hr N L V H ζ K0 b extra
  let obs:=fun n : ℕ=>Γsᵀ*ᵥsignalRegressor p (q+1) Y U (n:ℤ)
  let M0:=originalPrior+∑n∈Finset.range N,Matrix.vecMulVec (obs n) (obs n)
  let qsig:=polynomialFilter Bc U-polynomialFilter Ac Y
  let M0f:=Matrix.reindex (finSumFinEquiv : Fin (a+1)⊕Fin (k+1)≃Fin ((a+1)+(k+1))) finSumFinEquiv M0
  let rr:=fun t=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 t) (r t)
  let Yr:=fixedOutputSignal p q truth truth r 0
  let Ur:=fixedInputSignal p q truth truth r 0
  let rs:=fun n : ℕ=>Γsᵀ*ᵥsignalRegressor p (q+1) Yr Ur (n:ℤ)
  intro hL hV hH hζ hM hentry hZ T ell hell
  have hboundary:=source_record_boundary_entry_budget
    (sourceWhitenedTransferNumerator p (q+1) (a+1) D S W) Bc k N qsig cP extra Cb V H L ζ
    hCb hV hH hL hentry hζ
  have hYr (t : ℤ) : |Yr t|≤Ybound:=by
    by_cases ht : 0≤t
    · obtain ⟨n,rfl⟩:=Int.eq_ofNat_of_zero_le ht
      change |fixedOutputSignal p q truth truth r 0 (n:ℤ)|≤Ybound
      rw [actual_true_reference_output p q truth r hb]
      exact hr n
    · change |fixedOutputSignal p q truth truth r 0 t|≤Ybound
      rw [fixed_output_negative p q truth truth r 0 t (by omega),abs_zero]
      exact hYbound
  let As:=M0+(T:ℝ) • strongProjection (Fin (a+1)) (Fin (k+1))+
    (∑n∈Finset.range T,Matrix.vecMulVec (rs n) (rs n))+ell • weakProjection (Fin (a+1)) (Fin (k+1))
  have hs : ‖euclideanOperator (strongProjection (Fin (a+1)) (Fin (k+1))*As⁻¹)‖≤(K+K0)/(L+T):=
    hinverse Yr Ur (fixed_output_negative p q truth truth r 0) (fixed_input_negative p q truth truth r 0)
      (actual_true_reference_plant p q truth D Ac Bc hmodelA hmodelB r) hYr N T L ell K0 hL hell hM hboundary hZ
  have hreindex (n : ℕ) : rr n=fun i=>rs n (finSumFinEquiv.symm i):=by
    have hh:=source_fixed_regressor_coordinate_reindex p q (a+1) k truth truth Ac Bc S W r 0 n
    dsimp only at hh
    change Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)=_
    rw [hh]
    ext i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
      simp only [Fin.append_left,Fin.append_right,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd]
    all_goals rfl
  have hweak : Matrix.reindex (finSumFinEquiv : Fin (a+1)⊕Fin (k+1)≃Fin ((a+1)+(k+1))) finSumFinEquiv
      (weakProjection (Fin (a+1)) (Fin (k+1)))=1-E*Eᵀ:=by
    rw [←reindexed_strong_projection]
    ext i j
    refine Fin.addCases (fun c=>?_) (fun c=>?_) i
    all_goals refine Fin.addCases (fun d=>?_) (fun d=>?_) j
    all_goals simp [Matrix.reindex_apply,Matrix.submatrix_apply,strongProjection,weakProjection,
      Matrix.fromBlocks,Matrix.one_apply,Matrix.sub_apply,Matrix.zero_apply,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,eq_comm]
    all_goals intro he;have hv:=congrArg Fin.val he;simp only [Fin.coe_castAdd,Fin.coe_natAdd] at hv;omega
  have ha : Matrix.reindex (finSumFinEquiv : Fin (a+1)⊕Fin (k+1)≃Fin ((a+1)+(k+1))) finSumFinEquiv As=
      GramCov.initialReferenceEnvelope M0f (E*Eᵀ) rr T+ell • (1-E*Eᵀ):=by
    ext i j
    have hpentry:=congrFun (congrFun (reindexed_strong_projection (a+1) (k+1)) i) j
    have hwentry:=congrFun (congrFun hweak i) j
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply] at hpentry hwentry
    simp only [As,GramCov.initialReferenceEnvelope,M0f,Matrix.reindex_apply,Matrix.submatrix_apply,
      Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,smul_eq_mul]
    simp_rw [hreindex]
    rw [hpentry,hwentry]
  rw [←ha]
  exact (strong_inverse_reindex_bound (a+1) (k+1) As).trans hs

end GramCov.RecordMeasure
