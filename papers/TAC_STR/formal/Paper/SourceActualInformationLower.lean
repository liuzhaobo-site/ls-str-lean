import Paper.SourceCovarianceWindow
import Paper.SourceObservedInformation

set_option autoImplicit false
set_option maxHeartbeats 10000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators
open Paper002.Moment.BurstWindow

/-- Original B.3 actual information lower: the real B.2 event, actual beta energies, true-reference Gram, fixed boundary costs and the unchanged prior are assembled without a desired matrix bound as premise. -/
theorem source_actual_information_lower (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc : ℝ[X]) (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hb : truth (Fin.natAdd p 0)≠0)
    (hmin : ∀z : ℂ,‖z‖≤1→Polynomial.aeval z (D*Bc)≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hsize : m+k+1=p+(q+1))
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) :
    ∃δ : ℝ,0<δ ∧ ∀U l cComp Y : ℝ,0≤U→0<l→0<cComp→0≤Y→
      ∃Cf Cref Q cs cw CE c1 : ℝ,0<Cf ∧ 1≤Cref ∧ 0≤Q ∧ 0<cs ∧ 0<cw ∧ 0≤CE ∧ 0<c1 ∧
      ∀(s₀ : Paper002.ClosedState p q)(r w : ℕ→ℝ)(N : ℕ)(L H E Eβ : ℝ),
      let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
      let T:=sourceFiniteParameterMap p (q+1) m k Ac Bc S W
      let ee:=fun j=>coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij)
      let β:=fun j=>WithLp.toLp 2 (fun i : Fin m=>ee j (Fin.castAdd (k+1) i))
      let YY:=actualOutputSignal p q truth s₀ r w
      let UU:=actualInputSignal p q truth s₀ r w
      let edge:=2*(p+(q+1))
      let shift:=edge-(p+(q+1)-1)
      let ζ:=fun t=>actualAnnihilatorRemainderPair p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T ee YY UU (causalSignal r) t
      let Eprime:=E/2+∑t∈Finset.Ico edge N,((ζ t).2^2+∑i : Fin (m+(k+1)),(ζ t).1 i^2)
      let RQ:=CE*(Eβ+(shift:ℝ)*δ^2+U*shift+1)+(cs+cw)*edge
      let a:=cComp/(2*Cf)
      let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
      let ES:=strongEmbedding m (k+1)
      1≤L→L≤H→0≤Eβ→(∀j,|r j|≤Y)→
      (∀x : Vec (m+(k+1)),L*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ((Γᵀ*s₀.1.2*Γ)*ᵥx))→
      (∀j<N,‖WithLp.toLp 2 (ee j)‖≤δ)→
      actualJointPrincipalStatement p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T ee YY UU (causalSignal r) cComp E edge N→
      (∀M≤N,(∑j∈Finset.range M,‖β j‖^2)≤U*Real.log (1+(M:ℝ)/H)+Eβ)→
      (∀M≤N,l*Real.log (1+(M:ℝ)/H)-Eβ≤∑j∈Finset.range M,‖β j‖^2)→
      Eprime/Cf+a*RQ+a*(edge:ℝ)*Q^2≤L/2→
      ∀x : Vec (m+(k+1)),
        c1*(x ⬝ᵥ(referenceEnvelope (Γᵀ*s₀.1.2*Γ) (ES*ESᵀ) rr H N*ᵥx))≤
          x ⬝ᵥ((Γᵀ*(Paper002.closedRun p q truth s₀ r w N).1.2*Γ)*ᵥx) := by
  let edge:=2*(p+(q+1))
  obtain ⟨δ,hδ,hcov⟩:=source_actual_covariance_window p (q+1) m k edge (by dsimp only [edge];omega)
    D Ac Bc hD hDdeg hAc hA hB hsize S hS W hW
  refine ⟨δ,hδ,?_⟩
  intro U l cComp Y hU hl hcComp hY
  obtain ⟨Cf,hCf,hjoint⟩:=source_actual_joint_information_lower p q m k truth (1+D*Ac) (D*Bc) Ac Bc
    hTrueA hTrueB S W hbij δ hδ.le
  obtain ⟨Cref,Q,hCref,hQ,href⟩:=source_actual_reference_window_gram p q m k truth (1+D*Ac) (D*Bc) Ac Bc
    hmodelA hmodelB hb hmin S W Y hY
  obtain ⟨cs,cw,CE,hcs,hcw,hCE,hcov⟩:=hcov U l hU hl
  let a:=cComp/(2*Cf)
  have ha : 0<a:=div_pos hcComp (by positivity)
  obtain ⟨c1,hc1,hc11,habsorb⟩:=information_prior_absorption a Cref cs cw ha (zero_lt_one.trans_le hCref) hcs hcw
  refine ⟨Cf,Cref,Q,cs,cw,CE,c1,hCf,hCref,hQ,hcs,hcw,hCE,hc1,?_⟩
  intro s₀ r w N L H E Eβ
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let T:=sourceFiniteParameterMap p (q+1) m k Ac Bc S W
  let ee:=fun j=>coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij)
  let β:=fun j=>WithLp.toLp 2 (fun i : Fin m=>ee j (Fin.castAdd (k+1) i))
  let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
  let mref:=fun t=>frozenComparisonReference p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T (causalSignal r) (t:ℤ)
  let CC:=fun t=>frozenComparisonNoise p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T (ee (t-(p+(q+1)-1)))
  let ES:=strongEmbedding m (k+1)
  let P:=ES*ESᵀ
  let M0:=Γᵀ*s₀.1.2*Γ
  let MN:=Γᵀ*(Paper002.closedRun p q truth s₀ r w N).1.2*Γ
  let ell:=Real.log (1+(N:ℝ)/H)
  let shift:=edge-(p+(q+1)-1)
  let ζ:=fun t=>actualAnnihilatorRemainderPair p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T ee
    (actualOutputSignal p q truth s₀ r w) (actualInputSignal p q truth s₀ r w) (causalSignal r) t
  let Eprime:=E/2+∑t∈Finset.Ico edge N,((ζ t).2^2+∑i : Fin (m+(k+1)),(ζ t).1 i^2)
  let RQ:=CE*(Eβ+(shift:ℝ)*δ^2+U*shift+1)+(cs+cw)*edge
  intro hL hH hEβ hr hprior hsmall hcomp hupper hlower hentry x
  let xs:=fun i : Fin m=>x (Fin.castAdd (k+1) i)
  let ys:=fun i : Fin (k+1)=>x (Fin.natAdd m i)
  let sx:=‖WithLp.toLp 2 xs‖^2
  let wy:=‖WithLp.toLp 2 ys‖^2
  let nx:=‖WithLp.toLp 2 x‖^2
  let G:=∑j∈Finset.range N,(x ⬝ᵥrr j)^2
  let mm:=∑t∈Finset.Ico edge N,(x ⬝ᵥmref t)^2
  let qq:=∑t∈Finset.Ico edge N,x ⬝ᵥ((CC t*(CC t)ᵀ)*ᵥx)
  have hxy : Fin.append xs ys=x:=coordinate_vector_inverse m (k+1) x
  have hn : nx=sx+wy:=by
    have hh:=coordinate_vector_square (coordinatesOfVector m (k+1) x)
    rw [coordinate_vector_inverse,coordinate_square_euclidean] at hh
    exact hh
  have hpx : x ⬝ᵥ(P*ᵥx)=sx:=by
    dsimp only [P,sx,xs]
    rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,
      strong_embedding_transpose_action,←coordinate_square_euclidean]
    simp only [coordinateSquare,dotProduct,pow_two]
  have hnx : x ⬝ᵥx=nx:=by dsimp only [nx];rw [←coordinate_square_euclidean];simp only [coordinateSquare,dotProduct,pow_two]
  have hwx : x ⬝ᵥ((1-P)*ᵥx)=wy:=by rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,hpx,hnx,hn];ring
  have hBform : x ⬝ᵥ(referenceEnvelope M0 P rr H N*ᵥx)=x ⬝ᵥ(M0*ᵥx)+(N:ℝ)*sx+G+ell*wy:=by
    dsimp only [referenceEnvelope,GramCov.initialReferenceEnvelope,G,ell]
    simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sum_mulVec,dotProduct_add,
      dotProduct_smul,dotProduct_sum,smul_eq_mul,hpx,hwx]
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    exact quadratic_outer_real x (rr j)
  have hM:=hjoint s₀ r w edge N cComp E (by dsimp only [edge];omega) hsmall hcomp x
  have hR:=href r hr edge N x
  have hQcov:=hcov ee H Eβ N (hL.trans hH) hEβ hsmall hupper hlower xs ys
  dsimp only at hQcov
  rw [hxy,Matrix.sum_mulVec,dotProduct_sum] at hQcov
  have hjoint' : a*(mm+qq)-(Eprime/Cf)*nx≤x ⬝ᵥ(MN*ᵥx)-x ⬝ᵥ(M0*ᵥx):=by
    have he : (∑t∈Finset.Ico edge N,((x ⬝ᵥmref t)^2+x ⬝ᵥ((CC t*(CC t)ᵀ)*ᵥx)))=mm+qq:=Finset.sum_add_distrib
    change x ⬝ᵥ(M0*ᵥx)+a*(∑t∈Finset.Ico edge N,((x ⬝ᵥmref t)^2+x ⬝ᵥ((CC t*(CC t)ᵀ)*ᵥx)))-(Eprime/Cf)*nx≤x ⬝ᵥ(MN*ᵥx) at hM
    rw [he] at hM
    linarith only [hM]
  have hab:=habsorb (x ⬝ᵥ(M0*ᵥx)) (x ⬝ᵥ(MN*ᵥx)-x ⬝ᵥ(M0*ᵥx)) G mm qq (N:ℝ) ell sx wy nx L
    (Eprime/Cf) (Cref*(edge:ℝ)*Q^2) RQ
    (Finset.sum_nonneg (fun j hj=>sq_nonneg _)) (Nat.cast_nonneg N)
    (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg N) (zero_lt_one.trans_le (hL.trans hH)).le)))
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (zero_le_one.trans hL)
    (hprior x) hjoint' hR hQcov (by
      change Eprime/Cf+a*RQ+a*(Cref*(edge:ℝ)*Q^2)/Cref≤L/2
      have hcancel : a*(Cref*(edge:ℝ)*Q^2)/Cref=a*(edge:ℝ)*Q^2:=by
        field_simp [ne_of_gt (zero_lt_one.trans_le hCref)]
      rw [hcancel]
      exact hentry)
  change c1*(x ⬝ᵥ(referenceEnvelope M0 P rr H N*ᵥx))≤x ⬝ᵥ(MN*ᵥx)
  rw [hBform]
  simpa only [add_sub_cancel] using hab

end GramCov.RecordMeasure
