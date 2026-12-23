import Paper.SourceComparisonEnergy
import Paper.LocalNoiseEnergy
import Paper.CanonicalNoise

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
  MeasureTheory ProbabilityTheory Filter Set Paper002.Moment.BurstWindow
open scoped BigOperators ENNReal ProbabilityTheory

theorem source_noise_run_pathwise {Ω : Type*} {m : ℕ} (F : GramCov.RLS.Mat m) (c : Vec m)
    (w : ℕ→Ω→ℝ) (ω : Ω) (n : ℕ) :
    linearNoiseRun F c (fun j (_ : Unit)=>w j ω) n ()=linearNoiseRun F c w n ω := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [linearNoiseRun,ih]

/-- The exact Bc companion used by the actual Gamma has summable stable impulse coefficients. -/
theorem source_canonical_noise_summable (a : ℕ) (Bc : ℝ[X]) (hdeg : Bc.natDegree<a+1)
    (hmin : ∀z : ℂ,‖z‖≤1→(Bc.map Complex.ofRealHom).eval z≠0)
    (W : GramCov.RLS.Mat (a+1)) (hW : IsUnit W) :
    let b:=Polynomial.toFn (a+1) Bc
    let F:=CanonicalNoise.conjugateState (-W) (CanonicalNoise.companionMatrix b)
    let c:=(-W)*ᵥCanonicalNoise.inputImpulse b
    ∀i,Summable (fun j=>|((F^j)*ᵥc) i|) := by
  dsimp only
  have hp : Polynomial.ofFn (a+1) (Polynomial.toFn (a+1) Bc)=Bc:=
    Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg
  have hmin' : ∀z : ℂ,‖z‖≤1→
      ((Polynomial.ofFn (a+1) (Polynomial.toFn (a+1) Bc)).map Complex.ofRealHom).eval z≠0:=by
    simpa only [hp] using hmin
  have hs:=CanonicalNoise.companion_impulse_summable (Polynomial.toFn (a+1) Bc) hmin'
  have ht:=CanonicalNoise.transformed_impulse_summable
    (fun j=>(CanonicalNoise.companionMatrix (Polynomial.toFn (a+1) Bc))^j*ᵥ
      CanonicalNoise.inputImpulse (Polynomial.toFn (a+1) Bc)) hs (-W)
  intro i
  simpa only [CanonicalNoise.conjugate_power (-W) _ hW.neg] using ht i

/-- On the raw innovation energy event, actual stable noise plus the actual true-controller reference controls both needed B.3 matrix terms. -/
theorem source_actual_ideal_centered_bounds (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀z : ℂ,‖z‖≤1→((impulseInputPolynomial p q truth).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (F : GramCov.RLS.Mat m) (c : Vec m)
    (hc : ∀i,Summable (fun j=>|((F^j)*ᵥc) i|))
    (Y B : ℝ) (hY : 0≤Y) (hB : 0≤B) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let E:=strongEmbedding m (k+1)
    ∃Cphi Cxi : ℝ,0≤Cphi ∧ 0≤Cxi ∧ ∀(r w : ℕ→ℝ) (L : ℝ),0≤L→
    (∀j,|r j|≤Y)→(∀t : ℕ,(∑j∈Finset.range t,(w j)^2)≤B*(L+t))→
    let z:=fun n=>linearNoiseRun F c (fun j (_ : Unit)=>w j) n ()
    let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)
    let o:=fun n=>E*ᵥz n+φr n
    (∀t : ℕ,(∑j∈Finset.range t,‖WithLp.toLp 2 (o j)‖^2)≤Cphi*(L+t)) ∧
    (∀t : ℕ,∀x : Vec m,
      ‖WithLp.toLp 2 ((∑j∈Finset.range t,(Matrix.vecMulVec (z j) (z j)-(1:Mat m)))*ᵥx)‖^2≤
        Cxi^2*(L+t)^2*‖WithLp.toLp 2 x‖^2) := by
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
  let E:=strongEmbedding m (k+1)
  obtain ⟨C,hC,href⟩:=actual_true_reference_uniform p q truth hmin
  let Q:=‖euclideanOperator Γᵀ‖*C*Y
  let Kz:=∑i : Fin m,(∑'j,|((F^j)*ᵥc) i|)^2
  have hQ : 0≤Q:=mul_nonneg (mul_nonneg (norm_nonneg _) hC) hY
  have hKz : 0≤Kz:=Finset.sum_nonneg (fun i hi=>sq_nonneg _)
  refine ⟨2*Kz*B+2*Q^2,(m:ℝ)*(Kz*B+1),by positivity,by positivity,?_⟩
  intro r w L hL hr hw
  let z:=fun n=>linearNoiseRun F c (fun j (_ : Unit)=>w j) n ()
  let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth r 0 n) (r n)
  have hrr (t : ℕ) : ‖WithLp.toLp 2 (φr t)‖≤Q:=by
    have hh:=(euclideanOperator Γᵀ).le_opNorm
      (WithLp.toLp 2 (Paper002.closedPhi p q (fixedStateRun p q truth truth r 0 t) (r t)))
    rw [euclidean_operator_apply] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (href r Y hY hr t) (norm_nonneg _)).trans_eq (by dsimp only [Q];ring))
  have hz (t : ℕ) : (∑j∈Finset.range t,‖WithLp.toLp 2 (z j)‖^2)≤(Kz*B)*(L+t):=by
    have hh:=actual_stable_noise_prefix_energy F c hc (fun j (_ : Unit)=>w j) t ()
    exact hh.trans ((mul_le_mul_of_nonneg_left (hw t) hKz).trans_eq (by ring))
  constructor
  · intro t
    exact actual_ideal_prefix_energy E (strong_embedding_isometry m (k+1)) F c hc
      (fun j (_ : Unit)=>w j) (fun t (_ : Unit)=>φr t) Q B L hQ hB hL (fun t _=>hrr t) () hw t
  · intro t x
    exact centered_matrix_prefix_bound z L (Kz*B) hL (mul_nonneg hKz hB) hz t x

/-- Actual noise and reference terms have simultaneous conditional probability control from the original raw moment model, with constants before all initial matrices and c0. -/
theorem source_actual_ideal_centered_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q m k : ℕ) (truth : Vec (p+(q+1)))
    (hmin : ∀z : ℂ,‖z‖≤1→((impulseInputPolynomial p q truth).map Complex.ofRealHom).eval z≠0)
    (Ac Bc : ℝ[X]) (S : (Fin m → ℝ) →ₗ[ℝ] ((Fin p → ℝ) × (Fin (q+1) → ℝ)))
    (W : GramCov.RLS.Mat m) (F : GramCov.RLS.Mat m) (c : Vec m)
    (hc : ∀i,Summable (fun j=>|((F^j)*ᵥc) i|))
    (Y v s K η : ℝ) (hY : 0≤Y) (hv : 0<v) (hs : 2<s) (hs4 : s≤4) (hK : 0≤K) (hη : 0<η) :
    let Γ:=sourceCoordinateMatrix p q m k Ac Bc S W
    let E:=strongEmbedding m (k+1)
    ∃Cphi Cxi : ℝ,0≤Cphi ∧ 0≤Cxi ∧ ∀(ℱ : Filtration ℕ mΩ) (r w : ℕ→Ω→ℝ),
    (∀j,Measurable[ℱ (j+1)] (w j))→
    (∀j,μ[(fun ω=>(w j ω)^2)|ℱ j]=ᵐ[μ]fun _=>v)→
    (∀j,positiveConditionalMoment (ℱ j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal K)→
    (∀j ω,|r j ω|≤Y)→
    ∃G : Set Ω,MeasurableSet G ∧
      (fun _=>1-η)≤ᵐ[μ]μ[G.indicator (fun _=>(1:ℝ))|ℱ 0] ∧
      ∀ω∈G,∀L : ℝ,1≤L→
      let z:=fun n=>linearNoiseRun F c w n ω
      let φr:=fun n=>Γᵀ*ᵥPaper002.closedPhi p q (fixedStateRun p q truth truth (fun j=>r j ω) 0 n) (r n ω)
      let o:=fun n=>E*ᵥz n+φr n
      (∀t : ℕ,(∑j∈Finset.range t,‖WithLp.toLp 2 (o j)‖^2)≤Cphi*(L+t)) ∧
      (∀t : ℕ,∀x : Vec m,
        ‖WithLp.toLp 2 ((∑j∈Finset.range t,(Matrix.vecMulVec (z j) (z j)-(1:Mat m)))*ᵥx)‖^2≤
          Cxi^2*(L+t)^2*‖WithLp.toLp 2 x‖^2) := by
  dsimp only
  obtain ⟨R,hR,hnoise⟩:=uniform_noise_energy_probability μ v s K η hv hs hs4 hK hη
  let B:=v+1+R
  have hB : 0≤B:=by dsimp only [B];positivity
  obtain ⟨Cphi,Cxi,hCphi,hCxi,hbounds⟩:=source_actual_ideal_centered_bounds p q m k truth hmin Ac Bc S W F c hc Y B hY hB
  refine ⟨Cphi,Cxi,hCphi,hCxi,?_⟩
  intro ℱ r w hw hvar hhigh hr
  let G : Set Ω:={ω|∀N : ℕ,(∑j∈Finset.range N,(w j ω)^2)≤(v+1)*(N:ℝ)+R}
  have hG : MeasurableSet G:=by
    simp only [G,Set.setOf_forall]
    exact MeasurableSet.iInter (fun N=>measurableSet_le
      (Finset.measurable_sum _ (fun j hj=>((hw j).mono (ℱ.le (j+1)) le_rfl).pow_const 2)) measurable_const)
  refine ⟨G,hG,hnoise ℱ w hw hvar hhigh,?_⟩
  intro ω hω L hL
  have he (t : ℕ) : (∑j∈Finset.range t,(w j ω)^2)≤B*(L+t):=by
    have hh:=hω t
    have hn : 0≤(t:ℝ):=Nat.cast_nonneg _
    have hh' : R≤B*L:=by
      have hbR : R≤B:=by dsimp only [B];linarith
      exact hbR.trans (le_mul_of_one_le_right hB hL)
    have ht : (v+1)*(t:ℝ)≤B*(t:ℝ):=mul_le_mul_of_nonneg_right (by dsimp only [B];linarith) hn
    nlinarith only [hh,hh',ht]
  have hh:=hbounds (fun j=>r j ω) (fun j=>w j ω) L (by linarith) (fun j=>hr j ω) he
  dsimp only at hh
  simpa only [source_noise_run_pathwise] using hh

end GramCov.RecordMeasure
