import Paper.SourceB3Remainders
import Paper.SourceStrongLower

set_option autoImplicit false
set_option maxHeartbeats 10000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators
open Paper002.Moment.BurstWindow

/-- The actual direct upper and actual auxiliary-score transfer give one common nonnegative B.3 strong-energy remainder, with all leading constants selected before c0 and the path. -/
theorem source_actual_strong_energy_pair (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc : ℝ[X]) (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hb : truth (Fin.natAdd p 0)≠0)
    (hmin : ∀z : ℂ,‖z‖≤1→((D*Bc).map Complex.ofRealHom).eval z≠0)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hsize : m+k+1=p+(q+1))
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W))
    (K Cphi Cxi Cstop cAux cComp δball : ℝ) (hK : 0≤K) (hCphi : 0≤Cphi) (hCstop : 0≤Cstop)
    (hcAux : 0<cAux) (hcComp : 0<cComp) (hδball : 0<δball) :
    ∃Creg Cf cg δstar U l : ℝ,0≤Creg ∧ 0≤Cf ∧ 0<cg ∧ 0<δstar ∧ δstar≤δball ∧ 0≤U ∧ 0<l ∧
      U=2*Cf*Cstop/(cComp*cg) ∧ l=cAux/(16*(1+K^2*Cxi^2)) ∧
      ∀(s₀ : Paper002.ClosedState p q)(hI : s₀.1.2.PosDef)(r w : ℕ→ℝ)(z : ℕ→Vec m)
        (L H D0 J X Raux EL : ℝ)(N : ℕ)(Ecomp : ℝ),
      let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
      let ES:=strongEmbedding m (k+1)
      let M0:=Γᵀ*s₀.1.2*Γ
      let T:=sourceFiniteParameterMap p (q+1) m k Ac Bc S W
      let e:=fun j=>coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij)
      let rr:=fun j=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 j) (r j)
      let o:=fun j=>ES*ᵥz j+rr j
      let dd:=fun j=>Γᵀ*ᵥPaper002.closedTrajectory p q truth s₀ r w j-o j
      let R:=fun t=>ESᵀ*(GramCov.initialReferenceEnvelope M0 (ES*ESᵀ) rr t)⁻¹
      let Xi:=fun t=>∑j∈Finset.range t,(Matrix.vecMulVec (z j) (z j)-(1:Mat m))
      let CCross:=fun t=>∑j∈Finset.range t,Matrix.vecMulVec (z j) (rr j)
      let bar:=fun t=>R t*ᵥ(∑j∈Finset.range t,w j • o j)
      let edge:=2*(p+(q+1))
      let ζ:=fun t=>actualAnnihilatorRemainderPair p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T e
        (actualOutputSignal p q truth s₀ r w) (actualInputSignal p q truth s₀ r w) (causalSignal r) t
      let Eprime:=Ecomp/2+∑t∈Finset.Ico edge N,((ζ t).2^2+∑i : Fin (m+(k+1)),(ζ t).1 i^2)
      let Rlow:=Raux+16*Paper002.energy s₀.1.2 (s₀.1.1-truth)+8*(J+X)+
        96*(K^2*(Creg*(1+Cstop))*Cstop)*(D0+1)^2/L+48*Cphi*K^2*δstar^2*(Creg*(1+Cstop))*D0
      let Eβ:=Rlow/(8*(1+K^2*Cxi^2))+U*D0+2*EL/(cComp*cg)+(edge:ℝ)*δball^2
      1≤L→L≤H→0≤D0→0≤J→0≤X→0≤Raux→0≤EL→
      (∀x : Vec (m+(k+1)),L*‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M0*ᵥx))→
      (∀t,‖euclideanOperator (R t)‖≤K/(L+t))→
      (∀t,(∑j∈Finset.range t,‖WithLp.toLp 2 (o j)‖^2)≤Cphi*(L+t))→
      ‖WithLp.toLp 2 (physicalHistory p q s₀)‖^2≤D0→
      (∀n,Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth 0 w n) 0=ES*ᵥz n)→
      (∀t<N,∀x : Vec m,‖WithLp.toLp 2 (Xi t*ᵥx)‖^2≤Cxi^2*(L+t)^2*‖WithLp.toLp 2 x‖^2)→
      (∀j<N,‖WithLp.toLp 2 (e j)‖≤δstar)→
      (∀t≤N,Paper002.energy (Paper002.closedRun p q truth s₀ r w t).1.2
        ((Paper002.closedRun p q truth s₀ r w t).1.1-truth)+
        (∑j∈Finset.range t,(Paper002.closedResidual p q truth s₀ r w j)^2)≤Cstop*(D0+Real.log (1+(t:ℝ)/H)))→
      (∑t∈Finset.range N,‖WithLp.toLp 2 (R t*ᵥ(∑j∈Finset.range t,w j • dd j))‖^2)≤J→
      (∑t∈Finset.range N,(‖WithLp.toLp 2 ((R t*ES)*ᵥ(CCross t*ᵥe t))‖^2+
        ‖WithLp.toLp 2 (R t*ᵥ((CCross t)ᵀ*ᵥ(ESᵀ*ᵥe t)))‖^2))≤X→
      cAux*Real.log (1+(N:ℝ)/H)-Raux≤(∑t∈Finset.range N,‖WithLp.toLp 2 (bar t)‖^2)→
      actualJointPrincipalStatement p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T e
        (actualOutputSignal p q truth s₀ r w) (actualInputSignal p q truth s₀ r w) (causalSignal r) cComp Ecomp edge N→
      Eprime≤EL→
      0≤Eβ ∧ l*Real.log (1+(N:ℝ)/H)-Eβ≤∑j∈Finset.range N,‖WithLp.toLp 2 (ESᵀ*ᵥe j)‖^2 ∧
        (∑j∈Finset.range N,‖WithLp.toLp 2 (ESᵀ*ᵥe j)‖^2)≤U*Real.log (1+(N:ℝ)/H)+Eβ := by
  have hBfn : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0:=by
    intro z hz
    have hh:=hmin z hz
    simpa only [←hmodelB,input_polynomial_ofFn] using hh
  obtain ⟨Creg,hCreg,hlower⟩:=source_actual_strong_energy_lower p q m k truth hBfn hb Ac Bc S W hbij
  obtain ⟨Cf,cg,hCf,hcg,hupper⟩:=source_actual_direct_strong_upper p q m k truth D Ac Bc hD hDdeg hmodelA hmodelB hAc hA hB
    hTrueA hTrueB hsize S hS W hW hbij δball hδball.le
  let Bcoef:=48*Cphi*K^2*(Creg*(1+Cstop))
  have hBcoef : 0≤Bcoef:=by dsimp only [Bcoef];positivity
  obtain ⟨δ0,hδ0,hδsmall⟩:=strong_energy_small_ball cAux Bcoef hcAux hBcoef
  let δstar:=min δ0 δball
  let U:=2*Cf*Cstop/(cComp*cg)
  let den:=8*(1+K^2*Cxi^2)
  let l:=cAux/(2*den)
  have hden : 0<den:=by dsimp only [den];positivity
  have hδstar : 0<δstar:=lt_min hδ0 hδball
  have hU : 0≤U:=div_nonneg (by positivity) (mul_pos hcComp hcg).le
  refine ⟨Creg,Cf,cg,δstar,U,l,hCreg,hCf,hcg,hδstar,min_le_right _ _,hU,div_pos hcAux (by positivity),rfl,by dsimp only [l,den];ring,?_⟩
  intro s₀ hI r w z L H D0 J X Raux EL N Ecomp
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let ES:=strongEmbedding m (k+1)
  let e:=fun j=>coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij)
  let edge:=2*(p+(q+1))
  let Rlow:=Raux+16*Paper002.energy s₀.1.2 (s₀.1.1-truth)+8*(J+X)+
    96*(K^2*(Creg*(1+Cstop))*Cstop)*(D0+1)^2/L+48*Cphi*K^2*δstar^2*(Creg*(1+Cstop))*D0
  let Eprime:=Ecomp/2+∑t∈Finset.Ico edge N,
    ((actualAnnihilatorRemainderPair p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc)
      (sourceFiniteParameterMap p (q+1) m k Ac Bc S W) e (actualOutputSignal p q truth s₀ r w)
      (actualInputSignal p q truth s₀ r w) (causalSignal r) t).2^2+
    ∑i : Fin (m+(k+1)),(actualAnnihilatorRemainderPair p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc)
      (sourceFiniteParameterMap p (q+1) m k Ac Bc S W) e (actualOutputSignal p q truth s₀ r w)
      (actualInputSignal p q truth s₀ r w) (causalSignal r) t).1 i^2)
  let Rup:=2*EL/(cComp*cg)+(edge:ℝ)*δball^2
  intro hL hH hD0 hJ hX hRaux hEL hprior hR hphi hhist hnoise hXi he htotal hmart hcross haux hjoint hEprime
  have hsmall:=hδsmall δstar hδstar.le (min_le_left _ _)
  have hlo:=hlower s₀ hI r w z L H D0 K Cxi Cphi Cstop δstar J X hL hH hD0 hK hCphi hCstop hδstar.le
    hprior hR hphi hhist hnoise N cAux Raux hXi he htotal hmart hcross haux
  have hup:=hupper s₀ hI r w N cComp Ecomp Cstop D0 H hcComp
    (fun j hj=>(he j hj).trans (min_le_right _ _)) hjoint (htotal N le_rfl)
  have hV : 0≤Paper002.energy s₀.1.2 (s₀.1.1-truth):=by
    simpa only [Paper002.energy,star_trivial] using hI.posSemidef.2 (s₀.1.1-truth)
  have hRl : 0≤Rlow:=by dsimp only [Rlow];positivity
  have hRu : 0≤Rup:=by dsimp only [Rup];positivity
  have hup' : (∑j∈Finset.range N,‖WithLp.toLp 2 (ESᵀ*ᵥe j)‖^2)≤U*(D0+Real.log (1+(N:ℝ)/H))+Rup:=by
    change Eprime≤EL at hEprime
    change (∑j∈Finset.range N,‖WithLp.toLp 2 (ESᵀ*ᵥe j)‖^2)≤U*(D0+Real.log (1+(N:ℝ)/H))+
      2*Eprime/(cComp*cg)+(edge:ℝ)*δball^2 at hup
    have hh:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEprime (by norm_num : (0:ℝ)≤2)) (mul_pos hcComp hcg).le
    exact (hup.trans (add_le_add_right (add_le_add_left hh _) _)).trans_eq (by dsimp only [Rup];ring)
  have hell : 0≤Real.log (1+(N:ℝ)/H):=Real.log_nonneg (le_add_of_nonneg_right
    (div_nonneg (Nat.cast_nonneg N) (zero_lt_one.trans_le (hL.trans hH)).le))
  have hh:=strong_energy_common_remainder (fun _ : ℕ=>∑j∈Finset.range N,‖WithLp.toLp 2 (ESᵀ*ᵥe j)‖^2)
    (fun _=>Real.log (1+(N:ℝ)/H)) cAux Bcoef δstar den U D0 Rlow Rup hcAux hden hU hD0 hRl hRu hsmall
    (fun _=>hell) (fun _=>by convert hlo using 1 <;> dsimp only [Rlow,Bcoef,den] <;> ring) (fun _=>hup')
  have hresult:=And.intro hh.2.1 (And.intro (hh.2.2 0).1 (hh.2.2 0).2)
  simpa only [Rup,←add_assoc] using hresult

end GramCov.RecordMeasure
