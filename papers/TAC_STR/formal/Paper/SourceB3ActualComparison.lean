import Paper.SourceActualStrongPair
import Paper.SourceActualInformationLower
import Paper.SourceInformationUpper
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators
open Paper002.Moment.BurstWindow

/-- The actual B.1/B.2 prefix conclusions close both B.3 energy bounds and the two actual information inequalities, with one common strong-energy remainder. -/
theorem source_actual_b3_comparison_from_loss (p q m k : ℕ) (truth : Vec (p+(q+1)))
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
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (K Cphi Cxi Cz Cstop Cd cAux cComp Y : ℝ)
    (hK : 0≤K) (hCphi : 0≤Cphi) (hCz : 0≤Cz) (hCstop : 0≤Cstop) (hCd : 0≤Cd)
    (hcAux : 0<cAux) (hcComp : 0<cComp) (hY : 0≤Y) :
    ∃δ δinfo Creg Cf cg U l Ci Cref Q cs cw CE c1 C1 : ℝ,
      0<δ ∧ 0<δinfo ∧ δ≤δinfo ∧ 0≤Creg ∧ 0≤Cf ∧ 0<cg ∧ 0≤U ∧ 0<l ∧
      0<Ci ∧ 1≤Cref ∧ 0≤Q ∧ 0<cs ∧ 0<cw ∧ 0≤CE ∧ 0<c1 ∧ 0<C1 ∧
      ∀(s₀ : Paper002.ClosedState p q)(hI : s₀.1.2.PosDef)(r w : ℕ→ℝ)(z : ℕ→Vec m)
        (L H D0 J X Raux EL : ℝ)(N : ℕ)(Ecomp : ℕ→ℝ),
      let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
      let ES:=strongEmbedding m (k+1)
      let M0:=Γᵀ*s₀.1.2*Γ
      let T:=sourceFiniteParameterMap p (q+1) m k Ac Bc S W
      let run:=fun j=>Paper002.closedRun p q truth s₀ r w j
      let e:=fun j=>coordinateVector (canonicalError p q m k truth (run j).1.1 Ac Bc S W hbij)
      let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
      let o:=fun j=>ES*ᵥz j+rr j
      let dd:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j-o j
      let R:=fun t=>ESᵀ*(GramCov.initialReferenceEnvelope M0 (ES*ESᵀ) rr t)⁻¹
      let Xi:=fun t=>∑j∈Finset.range t,(Matrix.vecMulVec (z j) (z j)-(1:Mat m))
      let CCross:=fun t=>∑j∈Finset.range t,Matrix.vecMulVec (z j) (rr j)
      let bar:=fun t=>R t*ᵥ(∑j∈Finset.range t,w j • o j)
      let edge:=2*(p+(q+1))
      let shift:=edge-(p+(q+1)-1)
      let ζ:=fun t=>actualAnnihilatorRemainderPair p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T e
        (actualOutputSignal p q truth s₀ r w) (actualInputSignal p q truth s₀ r w) (causalSignal r) t
      let Eprime:=fun M=>Ecomp M/2+∑t∈Finset.Ico edge M,((ζ t).2^2+∑i : Fin (m+(k+1)),(ζ t).1 i^2)
      let Rlow:=Raux+16*Paper002.energy s₀.1.2 (s₀.1.1-truth)+8*(J+X)+
        96*(K^2*(Creg*(1+Cstop))*Cstop)*(D0+1)^2/L+48*Cphi*K^2*δ^2*(Creg*(1+Cstop))*D0
      let Eβ:=Rlow/(8*(1+K^2*Cxi^2))+U*D0+2*EL/(cComp*cg)+(edge:ℝ)*δinfo^2
      let RQ:=CE*(Eβ+(shift:ℝ)*δinfo^2+U*shift+1)+(cs+cw)*edge
      let a:=cComp/(2*Ci)
      1≤L→L≤H→0≤D0→D0≤L→0≤J→0≤X→0≤Raux→0≤EL→(∀j,|r j|≤Y)→
      (∀x : Vec (m+(k+1)),L*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M0*ᵥx))→
      (∀t,‖euclideanOperator (R t)‖≤K/(L+t))→
      (∀t,(∑j∈Finset.range t,‖WithLp.toLp 2 (o j)‖^2)≤Cphi*(L+t))→
      (∀t,(∑j∈Finset.range t,‖WithLp.toLp 2 (z j)‖^2)≤Cz*(L+t))→
      ‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2≤D0→
      (∀n,Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth 0 w n) 0=ES*ᵥz n)→
      (∀t<N,∀x : Vec m,‖WithLp.toLp 2 (Xi t*ᵥx)‖^2≤Cxi^2*(L+t)^2*‖WithLp.toLp 2 x‖^2)→
      (∀j<N,‖WithLp.toLp 2 (e j)‖≤δ)→
      (∀t≤N,Paper002.energy (run t).1.2 ((run t).1.1-truth)+
        (∑j∈Finset.range t,(Paper002.closedResidual p q truth s₀ r w j)^2)≤Cstop*(D0+Real.log (1+(t:ℝ)/H)))→
      (∀M≤N,(∑j∈Finset.range M,‖WithLp.toLp 2 (dd j)‖^2)≤Cd*(D0+Real.log (1+(M:ℝ)/H)))→
      (∀M≤N,(∑t∈Finset.range M,‖WithLp.toLp 2 (R t*ᵥ(∑j∈Finset.range t,w j • dd j))‖^2)≤J)→
      (∀M≤N,(∑t∈Finset.range M,(‖WithLp.toLp 2 ((R t*ES)*ᵥ(CCross t*ᵥe t))‖^2+
        ‖WithLp.toLp 2 (R t*ᵥ((CCross t)ᵀ*ᵥ(ESᵀ*ᵥe t)))‖^2))≤X)→
      (∀M≤N,cAux*Real.log (1+(M:ℝ)/H)-Raux≤(∑t∈Finset.range M,‖WithLp.toLp 2 (bar t)‖^2))→
      (∀M≤N,actualJointPrincipalStatement p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T e
        (actualOutputSignal p q truth s₀ r w) (actualInputSignal p q truth s₀ r w) (causalSignal r) cComp (Ecomp M) edge M)→
      (∀M≤N,Eprime M≤EL)→
      EL/Ci+a*RQ+a*(edge:ℝ)*Q^2≤L/2→
      0≤Eβ ∧
      (∀M≤N,l*Real.log (1+(M:ℝ)/H)-Eβ≤∑j∈Finset.range M,‖WithLp.toLp 2 (ESᵀ*ᵥe j)‖^2 ∧
        (∑j∈Finset.range M,‖WithLp.toLp 2 (ESᵀ*ᵥe j)‖^2)≤U*Real.log (1+(M:ℝ)/H)+Eβ) ∧
      ∀x : Vec (m+(k+1)),
        c1*(x ⬝ᵥ(referenceEnvelope M0 (ES*ESᵀ) rr H N*ᵥx))≤x ⬝ᵥ((Γᵀ*(run N).1.2*Γ)*ᵥx) ∧
        x ⬝ᵥ((Γᵀ*(run N).1.2*Γ)*ᵥx)≤C1*(x ⬝ᵥ(referenceEnvelope M0 (ES*ESᵀ) rr H N*ᵥx)) := by
  obtain ⟨δinfo,hδinfo,hInfo⟩:=source_actual_information_lower p q m k truth D Ac Bc hD hDdeg hmodelA hmodelB hb hmin
    hAc hA hB hTrueA hTrueB hsize S hS W hW hbij
  have hminmap : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0:=by
    intro z hz
    simpa only [Polynomial.aeval_def,Polynomial.eval_map] using hmin z hz
  obtain ⟨Creg,Cf,cg,δ,U,l,hCreg,hCf,hcg,hδ,hδle,hU,hl,hUeq,hleq,hPair⟩:=source_actual_strong_energy_pair
    p q m k truth D Ac Bc hD hDdeg hmodelA hmodelB hb hminmap hAc hA hB hTrueA hTrueB hsize S hS W hW hbij
    K Cphi Cxi Cstop cAux cComp δinfo hK hCphi hCstop hcAux hcComp hδinfo
  obtain ⟨Ci,Cref,Q,cs,cw,CE,c1,hCi,hCref,hQ,hcs,hcw,hCE,hc1,hInfoApply⟩:=hInfo U l cComp Y hU hl hcComp hY
  let C1:=4+3*Cz+3*Cd
  have hC1 : 0<C1:=by dsimp only [C1];positivity
  refine ⟨δ,δinfo,Creg,Cf,cg,U,l,Ci,Cref,Q,cs,cw,CE,c1,C1,hδ,hδinfo,hδle,hCreg,hCf,hcg,hU,hl,hCi,hCref,hQ,hcs,hcw,hCE,hc1,hC1,?_⟩
  intro s₀ hI r w z L H D0 J X Raux EL N Ecomp
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let ES:=strongEmbedding m (k+1)
  let run:=fun j=>Paper002.closedRun p q truth s₀ r w j
  let ee:=fun j=>canonicalError p q m k truth (run j).1.1 Ac Bc S W hbij
  let e:=fun j=>coordinateVector (ee j)
  let edge:=2*(p+(q+1))
  let Rlow:=Raux+16*Paper002.energy s₀.1.2 (s₀.1.1-truth)+8*(J+X)+
    96*(K^2*(Creg*(1+Cstop))*Cstop)*(D0+1)^2/L+48*Cphi*K^2*δ^2*(Creg*(1+Cstop))*D0
  let Eβ:=Rlow/(8*(1+K^2*Cxi^2))+U*D0+2*EL/(cComp*cg)+(edge:ℝ)*δinfo^2
  intro hL hH hD0 hDL hJ hX hRaux hEL hr hprior hR hphi hz hhist hnoise hXi he htotal hdeviation hmart hcross haux hjoint hEprime hsmall
  have hpair (M : ℕ) (hMN : M≤N) : 0≤Eβ ∧
      l*Real.log (1+(M:ℝ)/H)-Eβ≤∑j∈Finset.range M,‖WithLp.toLp 2 (ESᵀ*ᵥe j)‖^2 ∧
      (∑j∈Finset.range M,‖WithLp.toLp 2 (ESᵀ*ᵥe j)‖^2)≤U*Real.log (1+(M:ℝ)/H)+Eβ:=by
    exact hPair s₀ hI r w z L H D0 J X Raux EL M (Ecomp M) hL hH hD0 hJ hX hRaux hEL hprior hR hphi hhist hnoise
      (fun t ht=>hXi t (lt_of_lt_of_le ht hMN)) (fun j hj=>he j (lt_of_lt_of_le hj hMN))
      (fun t ht=>htotal t (ht.trans hMN)) (hmart M hMN) (hcross M hMN) (haux M hMN) (hjoint M hMN) (hEprime M hMN)
  have hEβ : 0≤Eβ:=(hpair 0 (Nat.zero_le _)).1
  refine ⟨hEβ,(fun M hMN=>(hpair M hMN).2),?_⟩
  have hlo:=hInfoApply s₀ r w N L H (Ecomp N) Eβ hL hH hEβ hr hprior
    (fun j hj=>(he j hj).trans hδle) (hjoint N le_rfl)
    (fun M hMN=>by simpa only [ES,strong_embedding_transpose_action,e,ee,run] using (hpair M hMN).2.2)
    (fun M hMN=>by simpa only [ES,strong_embedding_transpose_action,e,ee,run] using (hpair M hMN).2.1)
    (by
      have ha : 0≤cComp/(2*Ci):=by positivity
      exact (add_le_add_right (add_le_add_right (div_le_div_of_nonneg_right (hEprime N le_rfl) hCi.le) _) _).trans hsmall)
  have hu:=source_actual_information_upper p q m k truth Ac Bc S W s₀ r w z L H D0 Cz Cd hL hH hDL hCz hCd N hprior (hz N)
  intro x
  exact ⟨hlo x,hu (hdeviation N le_rfl) x⟩

end GramCov.RecordMeasure
