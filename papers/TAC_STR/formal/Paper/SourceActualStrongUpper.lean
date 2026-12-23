import Paper.SourceResidualCovariance

set_option autoImplicit false
set_option maxHeartbeats 8500000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
open scoped BigOperators
open Paper002.Moment.BurstWindow

/-- The B.2 physical coefficient map is exactly the same Gamma already used by B.1, after physical row reordering. -/
theorem source_finite_parameter_matrix (p q m k : ℕ) (Ac Bc : ℝ[X])
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ))) (W : GramCov.RLS.Mat m)
    (a : Fin p⊕Fin (q+1)) (j : Fin (m+(k+1))) :
    LinearMap.toMatrix' ((signedParameterEquiv p (q+1)).toLinearMap.comp
      (sourceFiniteParameterMap p (q+1) m k Ac Bc S W)) a j=
      sourceCoordinateMatrix p q m k Ac Bc S W (finSumFinEquiv a) j := by
  let T:=sourceFiniteParameterMap p (q+1) m k Ac Bc S W
  let e : Vec (m+(k+1)):=Pi.single j (1:ℝ)
  have hh:=source_coordinate_parameter_action p q m k Ac Bc S W (coordinatesOfVector m (k+1) e)
  rw [coordinate_vector_inverse] at hh
  have hh':=congrFun hh (finSumFinEquiv a)
  rw [Matrix.mulVec_single_one] at hh'
  have hm:=LinearMap.toMatrix'_mulVec ((signedParameterEquiv p (q+1)).toLinearMap.comp T) e
  rw [Matrix.mulVec_single_one] at hm
  have hm':=congrFun hm a
  change (LinearMap.toMatrix' ((signedParameterEquiv p (q+1)).toLinearMap.comp T)).col j a=
    (sourceCoordinateMatrix p q m k Ac Bc S W).col j (finSumFinEquiv a)
  rw [hm']
  change signedParameterEquiv p (q+1) (actualParameterMap p (q+1) m k Ac Bc S W
    (coordinatesOfVector m (k+1) e)) a=_
  cases a with
  | inl i=>simpa only [finSumFinEquiv_apply_left,Fin.append_left,signedParameterEquiv,LinearEquiv.coe_mk,Sum.elim_inl] using hh'.symm
  | inr i=>simpa only [finSumFinEquiv_apply_right,Fin.append_right,signedParameterEquiv,LinearEquiv.coe_mk,Sum.elim_inr] using hh'.symm

/-- The true frozen CE residual is the real closed-loop epsilon, with exact original time indexing. -/
theorem source_actual_true_residual (p q : ℕ) (truth : Vec (p+(q+1))) (D Ac Bc : ℝ[X])
    (hA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hB : impulseInputPolynomial p q truth=D*Bc) (s₀ : Paper002.ClosedState p q) (r w : ℕ→ℝ) (n : ℕ) :
    frozenCEResidual (1+D*Ac) (D*Bc) (actualOutputSignal p q truth s₀ r w)
      (actualInputSignal p q truth s₀ r w) (causalSignal r) (n:ℤ)=Paper002.closedResidual p q truth s₀ r w n := by
  have hp:=actual_projection_filter_pairing p q truth truth s₀ r w n
  have he : (1+D*Ac)-1= -impulseOutputPolynomial p q truth:=by rw [←hA];ring
  simp only [frozenCEResidual,he,←hB,map_neg,Pi.sub_apply,Pi.neg_apply,
    causalSignal,Int.natCast_nonneg,if_true,Int.toNat_natCast]
  simp only [Pi.add_apply] at hp
  change polynomialFilter (impulseInputPolynomial p q truth) (actualInputSignal p q truth s₀ r w) (n:ℤ)-
    -polynomialFilter (impulseOutputPolynomial p q truth) (actualOutputSignal p q truth s₀ r w) (n:ℤ)-r n=
      Paper002.closedTrajectory p q truth s₀ r w n ⬝ᵥtruth-r n
  linarith only [hp]

/-- Original B.3 direct upper bound on the same actual recursion: bounded H_f filtering and the actual joint B.2 residual event control total beta energy. -/
theorem source_actual_direct_strong_upper (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (D Ac Bc : ℝ[X]) (hD : D≠0) (hDdeg : D.natDegree≤k)
    (hmodelA : 1-impulseOutputPolynomial p q truth=1+D*Ac)
    (hmodelB : impulseInputPolynomial p q truth=D*Bc)
    (hAc : Ac.coeff 0=0) (hA : Ac=0 ∨ Ac.natDegree+k≤p) (hB : Bc.natDegree+k<q+1)
    (hTrueA : (1+D*Ac-1).natDegree≤p) (hTrueB : (D*Bc).natDegree<q+1)
    (hsize : m+k+1=p+(q+1))
    (S : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (hS : (numeratorCoefficientMap p (q+1) m Ac Bc).comp S=LinearMap.id)
    (W : GramCov.RLS.Mat m) (hW : IsUnit W)
    (hbij : Function.Bijective (actualParameterMap p (q+1) m k Ac Bc S W)) (δ : ℝ) (hδ : 0≤δ) :
    ∃Cf cg : ℝ,0≤Cf ∧ 0<cg ∧ ∀(s₀ : Paper002.ClosedState p q) (hI : s₀.1.2.PosDef)
      (r w : ℕ→ℝ) (N : ℕ) (cComp E Cstop D0 H : ℝ),
    let T:=sourceFiniteParameterMap p (q+1) m k Ac Bc S W
    let e:=fun j=>coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij)
    let Y:=actualOutputSignal p q truth s₀ r w
    let U:=actualInputSignal p q truth s₀ r w
    let edge:=2*(p+(q+1))
    let ζ:=fun t=>actualAnnihilatorRemainderPair p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T e Y U (causalSignal r) t
    let Eprime:=E/2+∑t∈Finset.Ico edge N,((ζ t).2^2+∑i : Fin (m+(k+1)),(ζ t).1 i^2)
    0<cComp→(∀j<N,‖WithLp.toLp 2 (e j)‖≤δ)→
    actualJointPrincipalStatement p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T e Y U (causalSignal r) cComp E edge N→
    Paper002.energy (Paper002.closedRun p q truth s₀ r w N).1.2
      ((Paper002.closedRun p q truth s₀ r w N).1.1-truth)+
      (∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2)≤Cstop*(D0+Real.log (1+(N:ℝ)/H))→
    (∑j∈Finset.range N,‖WithLp.toLp 2 ((strongEmbedding m (k+1))ᵀ*ᵥe j)‖^2)≤
      (2*Cf*Cstop/(cComp*cg))*(D0+Real.log (1+(N:ℝ)/H))+2*Eprime/(cComp*cg)+(edge:ℝ)*δ^2 := by
  obtain ⟨Cf,hCf,hfilter⟩:=source_actual_annihilator_residual_upper p (q+1) (m+(k+1))
    (1+D*Ac) (D*Bc) hTrueA hTrueB (sourceFiniteParameterMap p (q+1) m k Ac Bc S W) δ hδ
  obtain ⟨cg,Cg,hcg,hCg,hgain⟩:=source_actual_frozen_residual_gain p (q+1) m k D Ac Bc hD hDdeg hAc hA hB hsize S hS W hW
  refine ⟨Cf,cg,hCf,hcg,?_⟩
  intro s₀ hI r w N cComp E Cstop D0 H
  dsimp only
  let T:=sourceFiniteParameterMap p (q+1) m k Ac Bc S W
  let e:=fun j=>coordinateVector (canonicalError p q m k truth (Paper002.closedRun p q truth s₀ r w j).1.1 Ac Bc S W hbij)
  let Y:=actualOutputSignal p q truth s₀ r w
  let U:=actualInputSignal p q truth s₀ r w
  let edge:=2*(p+(q+1))
  let b:=p+(q+1)-1
  let CC:=fun t=>frozenComparisonNoise p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T (e (t-b))
  let rr:=fun t : ℕ=>frozenComparisonReference p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T (causalSignal r) (t:ℤ)
  let βsq:=fun j=>‖WithLp.toLp 2 ((strongEmbedding m (k+1))ᵀ*ᵥe j)‖^2
  let ζ:=fun t=>actualAnnihilatorRemainderPair p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T e Y U (causalSignal r) t
  let Eprime:=E/2+∑t∈Finset.Ico edge N,((ζ t).2^2+∑i : Fin (m+(k+1)),(ζ t).1 i^2)
  intro hc hsmall hjoint htotal
  have hfiltered:=hfilter e Y U (causalSignal r) (Paper002.closedResidual p q truth s₀ r w) edge N
    (by dsimp only [edge];omega) hsmall (source_actual_true_residual p q truth D Ac Bc hmodelA hmodelB s₀ r w)
  have hsum : cg*(∑t∈Finset.Ico edge N,βsq (t-b))≤
      ∑t∈Finset.Ico edge N,((e (t-b) ⬝ᵥrr t)^2+e (t-b) ⬝ᵥ((CC t*(CC t)ᵀ)*ᵥe (t-b))):=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    have hh:=(hgain (e (t-b))).1
    dsimp only [βsq]
    rw [strong_embedding_transpose_action]
    exact hh.trans (le_add_of_nonneg_left (sq_nonneg _))
  have hJoint : (cComp/2)*(∑t∈Finset.Ico edge N,((e (t-b) ⬝ᵥrr t)^2+
      e (t-b) ⬝ᵥ((CC t*(CC t)ᵀ)*ᵥe (t-b))))-Eprime≤
      ∑t∈Finset.Ico edge N,(actualFilteredResidual p (q+1) (m+(k+1)) (1+D*Ac) (D*Bc) T e Y U (causalSignal r) t)^2:=hjoint.2
  have hdelayed : (cComp*cg)*(∑t∈Finset.Ico edge N,βsq (t-b))≤
      2*Cf*(∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2)+2*Eprime:=by
    have hh:=mul_le_mul_of_nonneg_left hsum (by positivity : 0≤cComp/2)
    nlinarith only [hh,hJoint,hfiltered]
  have hsmallβ (j : ℕ) (hj : j<N) : βsq j≤δ^2:=by
    have hs:=coordinate_vector_square (coordinatesOfVector m (k+1) (e j))
    rw [coordinate_vector_inverse,coordinate_square_euclidean] at hs
    have hb:=pow_le_pow_left₀ (norm_nonneg _) (hsmall j hj) 2
    have hw:=sq_nonneg ‖(coordinatesOfVector m (k+1) (e j)).2‖
    dsimp only [βsq]
    rw [strong_embedding_transpose_action]
    change ‖WithLp.toLp 2 (fun i : Fin m=>e j (Fin.castAdd (k+1) i))‖^2≤δ^2
    change ‖WithLp.toLp 2 (e j)‖^2=‖WithLp.toLp 2 (fun i : Fin m=>e j (Fin.castAdd (k+1) i))‖^2+_ at hs
    nlinarith only [hs,hb,hw]
  have hprefix:=shifted_prefix_energy_upper βsq b edge N (by dsimp only [b,edge];omega) (δ^2) (sq_nonneg δ) hsmallβ
  have hV : 0≤Paper002.energy (Paper002.closedRun p q truth s₀ r w N).1.2
      ((Paper002.closedRun p q truth s₀ r w N).1.1-truth):=by
    simpa only [Paper002.energy,star_trivial] using
      (Paper002.closed_information_positive p q truth s₀ hI r w N).posSemidef.2
        ((Paper002.closedRun p q truth s₀ r w N).1.1-truth)
  have hloss : (∑j∈Finset.range N,(Paper002.closedResidual p q truth s₀ r w j)^2)≤
      Cstop*(D0+Real.log (1+(N:ℝ)/H)):=by linarith only [htotal,hV]
  have hmult:=mul_le_mul_of_nonneg_left hloss (by positivity : 0≤2*Cf)
  have hden : 0<cComp*cg:=mul_pos hc hcg
  have hbound : (∑j∈Finset.range N,βsq j)≤
      (2*Cf*Cstop*(D0+Real.log (1+(N:ℝ)/H))+2*Eprime)/(cComp*cg)+(edge:ℝ)*δ^2:=by
    have hd : (∑t∈Finset.Ico edge N,βsq (t-b))≤
        (2*Cf*Cstop*(D0+Real.log (1+(N:ℝ)/H))+2*Eprime)/(cComp*cg):=by
      apply (le_div_iff₀ hden).mpr
      nlinarith only [hdelayed,hmult]
    exact hprefix.trans (add_le_add_right hd _)
  convert hbound using 1 <;> ring

end GramCov.RecordMeasure
