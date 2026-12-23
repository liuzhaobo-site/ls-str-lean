import Paper.AuxiliarySource
import Paper.SourceCoordinateRLS
import Paper.SourcePredictability
import Paper.ActualReferenceUniform
import Paper.B2WhitenedCoordinates
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter
open GramCov.SourceWeak GramCov.FrozenDerivative GramCov.FrozenTracking GramCov.LocalEnergy
open Paper002 Paper002.Moment Paper002.Moment.BurstWindow
open scoped BigOperators Topology ENNReal ProbabilityTheory MatrixOrder
namespace GramCov.AuxiliaryScore

theorem source_canonical_noise_reachable_stable (r : ℕ) (Bc : ℝ[X])
    (hdegree : Bc.natDegree<r+1)
    (hmin : ∀z : ℂ,‖z‖≤1→(Bc.map Complex.ofRealHom).eval z≠0)
    (W : GramCov.RLS.Mat (r+1)) (hW : IsUnit W) :
    let b:=Polynomial.toFn (r+1) Bc
    let F:=GramCov.CanonicalNoise.conjugateState (-W) (GramCov.CanonicalNoise.companionMatrix b)
    let c:=(-W)*ᵥGramCov.CanonicalNoise.inputImpulse b
    (∀x : GramCov.RLS.Vec (r+1),(∀a<r+1,x ⬝ᵥ(F^a*ᵥc)=0)→x=0) ∧
    ∀i,Summable (fun n=>|(F^n*ᵥc) i|) := by
  dsimp only
  let b:=Polynomial.toFn (r+1) Bc
  have hp : Polynomial.ofFn (r+1) b=Bc:=Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hdegree
  have hminb : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (r+1) b).map Complex.ofRealHom).eval z≠0:=by
    simpa only [hp] using hmin
  have hb : b 0≠0:=by
    have hh:=hminb 0 (by simp)
    simpa [←Polynomial.coeff_zero_eq_eval_zero] using hh
  refine ⟨GramCov.CanonicalNoise.conjugate_reachability (-W) _ hW.neg _ (r+1)
    (GramCov.CanonicalNoise.companion_finite_reachability b hb),?_⟩
  have ht:=GramCov.CanonicalNoise.transformed_impulse_summable
    (fun n=>(GramCov.CanonicalNoise.companionMatrix b)^n*ᵥGramCov.CanonicalNoise.inputImpulse b)
    (GramCov.CanonicalNoise.companion_impulse_summable b hminb) (-W)
  intro i
  simpa only [GramCov.CanonicalNoise.conjugate_power (-W) _ hW.neg] using ht i

theorem source_actual_auxiliary_log_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p q r k : ℕ) (truth : Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (hdegree : Bc.natDegree<r+1)
    (hmin : ∀z : ℂ,‖z‖≤1→(Bc.map Complex.ofRealHom).eval z≠0)
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (S : (Fin (r+1)→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat (r+1)) (hW : IsUnit W)
    (hbij : Function.Bijective (actualParameterMap p (q+1) (r+1) k Ac Bc S W))
    (s v K Y η : ℝ) (hs : 2<s) (hs4 : s≤4) (hv : 0<v) (hK : 0≤K) (hY : 0≤Y) (hη : 0<η) :
    let Γ:=sourceCoordinateMatrix p q (r+1) k Ac Bc S W
    let E:=strongEmbedding (r+1) (k+1)
    let b:=Polynomial.toFn (r+1) Bc
    let F:=GramCov.CanonicalNoise.conjugateState (-W) (GramCov.CanonicalNoise.companionMatrix b)
    let c:=(-W)*ᵥGramCov.CanonicalNoise.inputImpulse b
    ∃cstar Rstar : ℝ,0<cstar ∧ 0≤Rstar ∧
      ∀(fil : Filtration ℕ mΩ) (s₀ : Ω→Paper002.ClosedState p q)
        (ref w : ℕ→Ω→ℝ),
      Measurable[fil 0] s₀→(∀ω,(s₀ ω).1.2.PosDef)→
      (∀j,Measurable[fil 0] (ref j))→(∀j ω,|ref j ω|≤Y)→
      (∀j,Measurable[fil (j+1)] (w j))→
      (∀j,μ[w j|fil j]=ᵐ[μ]fun _=>0)→
      (∀j,μ[(fun ω=>(w j ω)^2)|fil j]=ᵐ[μ]fun _=>v)→
      (∀j,positiveConditionalMoment (fil j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
      let M₀:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
      let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q
        (fixedStateRun p q truth truth (fun i=>ref i ω) 0 j) (ref j ω)
      (∀ω x,‖WithLp.toLp 2 x‖^2≤x ⬝ᵥ(M₀ ω*ᵥx))→
      μ[({ω|∃T : ℕ,(∑t∈Finset.range T,
        ‖WithLp.toLp 2 (projectedAuxiliaryScore E F c M₀ w rr t ω)‖^2)<
        cstar*Real.log (1+(T:ℝ)/(1+‖GramCov.euclideanOperator (M₀ ω)‖))-Rstar}).indicator
        (fun _=>(1:ℝ))|fil 0]≤ᵐ[μ]fun _=>η := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q (r+1) k Ac Bc S W
  let E:=strongEmbedding (r+1) (k+1)
  let b:=Polynomial.toFn (r+1) Bc
  let F:=GramCov.CanonicalNoise.conjugateState (-W) (GramCov.CanonicalNoise.companionMatrix b)
  let c:=(-W)*ᵥGramCov.CanonicalNoise.inputImpulse b
  obtain ⟨hreach,hstable⟩:=source_canonical_noise_reachable_stable r Bc hdegree hmin W hW
  obtain ⟨Ct,hCt,htrue⟩:=actual_true_reference_uniform p q truth (by simpa only [input_polynomial_ofFn] using hB)
  let R:=‖GramCov.euclideanOperator Γᵀ‖*Ct*Y
  have hR : 0≤R:=by dsimp only [R];positivity
  obtain ⟨cstar,Rstar,hcs,hRs,happly⟩:=original_auxiliary_log_probability μ (r+1) ((r+1)+(k+1))
    (Nat.zero_lt_succ r) F c (r+1) hreach hstable s v K R η hs hs4 hv hK hR hη
  refine ⟨cstar,Rstar,hcs,hRs,?_⟩
  intro fil s₀ ref w hs₀ hI href hrefb hw hmean hvar hhigh
  let M₀:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
  let rr:=fun j ω=>Γᵀ*ᵥPaper002.closedPhi p q
    (fixedStateRun p q truth truth (fun i=>ref i ω) 0 j) (ref j ω)
  intro hprior
  have hMm : Measurable[fil 0] M₀:=@fixed_congruence_measurable Ω (fil 0) _ _ Γ _ hs₀.fst.snd
  have hM (ω : Ω) : (M₀ ω).PosDef:=rectangular_congruence_positive Γ (s₀ ω).1.2 (hI ω)
    (source_coordinate_bijective p q (r+1) k Ac Bc S W hbij).1
  have hrrm (j : ℕ) : Measurable[fil 0] (rr j):=by
    have hstate:=@fixed_state_run_measurable Ω (fil 0) p q truth (fun _=>truth) ref
      (fun _ _=>0) measurable_const j (fun i _=>href i) (fun _ _=>measurable_const)
    exact @fixed_matrix_mulVec_measurable Ω (fil 0) _ _ Γᵀ _
      (@Paper002.measurable_closed_phi Ω (fil 0) p q _ _ hstate (href j))
  have hrrb (j : ℕ) (ω : Ω) : ‖WithLp.toLp 2 (rr j ω)‖≤R:=by
    have hh:=(GramCov.euclideanOperator Γᵀ).le_opNorm
      (WithLp.toLp 2 (Paper002.closedPhi p q
        (fixedStateRun p q truth truth (fun i=>ref i ω) 0 j) (ref j ω)))
    rw [GramCov.euclidean_operator_apply] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (htrue (fun i=>ref i ω) Y hY (fun i=>hrefb i ω) j)
      (norm_nonneg _)).trans_eq (by dsimp only [R];ring))
  exact happly fil E (strong_embedding_isometry (r+1) (k+1)) w hw hmean
    (fun j=>by simpa only [pow_two] using hvar j) hhigh rr hrrm hrrb M₀ hMm hM hprior

end GramCov.AuxiliaryScore
