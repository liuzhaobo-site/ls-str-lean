import Paper.ScoreLower
import Paper.GrowthState
import Paper.B2StableCoordinates
import LegacyPaper002.CompanionStability
import Mathlib.LinearAlgebra.Matrix.ToLin
set_option autoImplicit false
namespace GramCov.CanonicalNoise
open Real Matrix RLS Paper002.Moment
open scoped BigOperators

noncomputable def companionMatrix {q : ℕ} (b : Vec (q+1)) : Mat (q+1) :=
  LinearMap.toMatrix' (companionLinear b)
noncomputable def inputImpulse {q : ℕ} (b : Vec (q+1)) : Vec (q+1) :=
  (b 0)⁻¹ • (Pi.single 0 (1:ℝ):Vec (q+1))

theorem companion_matrix_action {q : ℕ} (b x : Vec (q+1)) :
    companionMatrix b *ᵥx=inputCompanion b x := by
  exact LinearMap.toMatrix'_mulVec (companionLinear b) x

theorem companion_power_action {q : ℕ} (b x : Vec (q+1)) (n : ℕ) :
    (companionMatrix b)^n *ᵥx=companionOrbit b x n := by
  induction n with
  | zero => simp [companionOrbit]
  | succ n ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,ih,companion_matrix_action]
    rfl

theorem companion_orbit_shift {q : ℕ} (b x : Vec (q+1)) (n : ℕ) (i : Fin (q+1))
    (hi : n ≤ i.val) : companionOrbit b x n i=x ⟨i.val-n,by omega⟩ := by
  induction n generalizing i with
  | zero =>
    simp only [companionOrbit,Nat.sub_zero]
  | succ n ih =>
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hi
      simp only [Fin.val_zero] at hi
      omega
    · intro hi
      change companionOrbit b x n j.castSucc=x _
      rw [ih j.castSucc (by simp only [Fin.coe_castSucc];simp only [Fin.val_succ] at hi;omega)]
      congr 1
      apply Fin.ext
      simp only [Fin.coe_castSucc,Fin.val_succ]
      omega

theorem impulse_diagonal {q : ℕ} (b : Vec (q+1)) (n : ℕ) (hn : n<q+1) :
    ((companionMatrix b)^n *ᵥinputImpulse b) ⟨n,hn⟩=(b 0)⁻¹ := by
  rw [companion_power_action,companion_orbit_shift b (inputImpulse b) n ⟨n,hn⟩ le_rfl]
  simp [inputImpulse]

theorem impulse_above_diagonal {q : ℕ} (b : Vec (q+1)) (n : ℕ) (i : Fin (q+1)) (hi : n < i.val) :
    ((companionMatrix b)^n *ᵥinputImpulse b) i=0 := by
  rw [companion_power_action,companion_orbit_shift b (inputImpulse b) n i hi.le]
  have hne : (⟨i.val-n,by omega⟩ : Fin (q+1))≠0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero] at hv
    omega
  simp [inputImpulse,Pi.single_eq_of_ne hne]

theorem companion_finite_reachability {q : ℕ} (b : Vec (q+1)) (hb : b 0≠0) :
    ∀ x : Vec (q+1),(∀ a<q+1,x ⬝ᵥ((companionMatrix b)^a *ᵥinputImpulse b)=0) → x=0 := by
  intro x hx
  have hzero (n : ℕ) : ∀ hn : n<q+1,x ⟨n,hn⟩=0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      let i : Fin (q+1) := ⟨n,hn⟩
      have he : x ⬝ᵥ((companionMatrix b)^n *ᵥinputImpulse b)=x i*(b 0)⁻¹ := by
        unfold dotProduct
        rw [Finset.sum_eq_single i]
        · rw [impulse_diagonal]
        · intro j hj hji
          by_cases hjn : j.val<n
          · have hjzero : x j=0 := ih j.val hjn j.isLt
            rw [hjzero,zero_mul]
          · have hjn' : n<j.val := by
              have hv : j.val≠n := by intro he;apply hji;apply Fin.ext;exact he
              omega
            rw [impulse_above_diagonal b n j hjn',mul_zero]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      have he0 := hx n hn
      rw [he] at he0
      exact (mul_eq_zero.mp he0).resolve_right (inv_ne_zero hb)
  ext i
  exact hzero i.val i.isLt



theorem companion_step_affine {q : ℕ} (b x : Vec (q+1)) (f : ℝ) :
    companionMatrix b *ᵥx+f • inputImpulse b=inputNext b f x := by
  rw [companion_matrix_action,GrowthState.input_next_affine]
  simp only [inputImpulse,smul_smul,div_eq_mul_inv]

theorem fir_initial_state {q : ℕ} (b : Vec (q+1)) (r : ℕ → ℝ) :
    firKnownRegressor (Polynomial.ofFn (q+1) b) r (q+1) 0=r 0 • inputImpulse b := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [firKnownRegressor,Fin.val_zero,Nat.sub_zero,le_refl,ite_true,
      firKnownSignal,Paper002.causalConvolution,Nat.zero_sub,
      inputImpulse,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.constantCoeff_inv]
    simp only [Polynomial.constantCoeff_coe,
      Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ q)]
    simp [mul_comm]
  · simp [firKnownRegressor,inputImpulse,Fin.val_succ]

theorem actual_inverse_lag_run {q : ℕ} (b : Vec (q+1)) (hb : b 0≠0)
    {Ω : Type*} (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    linearNoiseRun (companionMatrix b) (inputImpulse b) w (n+1) ω=
      firKnownRegressor (Polynomial.ofFn (q+1) b) (fun i=>w i ω) (q+1) n := by
  induction n with
  | zero => simp only [linearNoiseRun,Matrix.mulVec_zero,zero_add];exact (fir_initial_state b (fun i=>w i ω)).symm
  | succ n ih =>
    rw [linearNoiseRun,ih,companion_step_affine]
    exact (frozen_regressor_recursion b hb (fun i=>w i ω) n).symm

noncomputable def conjugateState {m : ℕ} (U F : Mat m) : Mat m := U*F*U⁻¹

theorem conjugate_step {m : ℕ} (U F : Mat m) (hU : IsUnit U) (x : Vec m) :
    conjugateState U F *ᵥ(U *ᵥx)=U *ᵥ(F *ᵥx) := by
  have hi : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  simp only [conjugateState,Matrix.mulVec_mulVec,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul U hi,Matrix.mul_one]

theorem conjugate_power {m : ℕ} (U F : Mat m) (hU : IsUnit U) (x : Vec m) (n : ℕ) :
    (conjugateState U F)^n *ᵥ(U *ᵥx)=U *ᵥ(F^n *ᵥx) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,ih,conjugate_step U F hU]
    rw [pow_succ',← Matrix.mulVec_mulVec]

theorem conjugate_actual_run {m : ℕ} (U F : Mat m) (hU : IsUnit U) (c : Vec m)
    {Ω : Type*} (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    linearNoiseRun (conjugateState U F) (U *ᵥc) w n ω=
      U *ᵥlinearNoiseRun F c w n ω := by
  induction n with
  | zero => simp [linearNoiseRun]
  | succ n ih =>
    rw [linearNoiseRun,ih,conjugate_step U F hU,linearNoiseRun,
      Matrix.mulVec_add,Matrix.mulVec_smul]

theorem conjugate_reachability {m : ℕ} (U F : Mat m) (hU : IsUnit U) (c : Vec m)
    (B : ℕ) (hreach : ∀ x : Vec m,(∀ a <B,x ⬝ᵥ(F^a *ᵥc)=0) → x=0) :
    ∀ x : Vec m,(∀ a <B,x ⬝ᵥ((conjugateState U F)^a *ᵥ(U *ᵥc))=0) → x=0 := by
  intro x hx
  have hz : Uᵀ *ᵥx=0 := hreach _ (fun a ha=>by
    have he := hx a ha
    rw [conjugate_power U F hU,Matrix.dotProduct_mulVec] at he
    simpa only [Matrix.mulVec_transpose] using he)
  have hi : IsUnit Uᵀ.det := (Matrix.det_transpose U) ▸ ((Matrix.isUnit_iff_isUnit_det U).mp hU)
  have ht := congrArg (fun z=> (Uᵀ)⁻¹ *ᵥz) hz
  simpa only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul Uᵀ hi,
    Matrix.one_mulVec,Matrix.mulVec_zero] using ht



noncomputable def impulseCovariance {m : ℕ} (g : ℕ → Vec m) : Mat m :=
  fun i j=>∑'n,g n i*g n j

theorem l1_coordinate_product {m : ℕ} (g : ℕ → Vec m)
    (hg : ∀ i, Summable (fun n=>|g n i|)) (i j : Fin m) :
    Summable (fun n=>g n i*g n j) := by
  apply Summable.of_norm_bounded ((hg i).mul_right (∑'n,|g n j|))
  intro n
  simp only [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left ((hg j).le_tsum n (fun _ _=>abs_nonneg _)) (abs_nonneg _)

theorem companion_impulse_summable {q : ℕ} (b : Vec (q+1))
    (hmin : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0) :
    ∀ i, Summable (fun n=>|((companionMatrix b)^n *ᵥinputImpulse b) i|) := by
  intro i
  simpa only [companion_power_action] using companion_orbit_coordinate_summable b hmin (inputImpulse b) i



theorem impulse_covariance_quadratic {m : ℕ} (g : ℕ → Vec m)
    (hg : ∀ i, Summable (fun n=>|g n i|)) (x : Vec m) :
    x ⬝ᵥ(impulseCovariance g *ᵥx)=∑'n,(x ⬝ᵥg n)^2 := by
  have hs (i j : Fin m) : Summable (fun n=>x i*(g n i*g n j*x j)) :=
    ((l1_coordinate_product g hg i j).mul_right (x j)).mul_left (x i)
  have hrow (i : Fin m) :
      x i*(∑j,(∑'n,g n i*g n j)*x j)=∑'n,∑j,x i*(g n i*g n j*x j) := by
    rw [Finset.mul_sum]
    simp_rw [← tsum_mul_right,← tsum_mul_left]
    exact (Summable.tsum_finsetSum (fun j _=>hs i j)).symm
  change (∑i,x i*(∑j,(∑'n,g n i*g n j)*x j))=_
  simp_rw [hrow]
  rw [← Summable.tsum_finsetSum (fun i _=>summable_sum (fun j _=>hs i j))]
  apply tsum_congr
  intro n
  simp only [dotProduct,pow_two,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem impulse_projection_square_summable {m : ℕ} (g : ℕ → Vec m)
    (hg : ∀ i, Summable (fun n=>|g n i|)) (x : Vec m) :
    Summable (fun n=>(x ⬝ᵥg n)^2) := by
  have hs : Summable (fun n=>∑i,∑j,x i*(g n i*g n j*x j)) :=
    summable_sum (fun i _=>summable_sum (fun j _=>
      ((l1_coordinate_product g hg i j).mul_right (x j)).mul_left (x i)))
  apply hs.congr
  intro n
  simp only [dotProduct,pow_two,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem reachable_impulse_covariance_positive {m : ℕ} (F : Mat m) (c : Vec m)
    (hg : ∀ i, Summable (fun n=>|((F^n)*ᵥc) i|)) (B : ℕ)
    (hreach : ∀ x : Vec m,(∀ a <B,x ⬝ᵥ(F^a *ᵥc)=0) → x=0) :
    (impulseCovariance (fun n=>F^n *ᵥc)).PosDef := by
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,impulseCovariance]
    apply tsum_congr
    intro n
    ring
  · intro x hx
    simp only [star_trivial]
    rw [impulse_covariance_quadratic _ hg]
    have hb : 0<∑a∈Finset.range B,(x ⬝ᵥ(F^a *ᵥc))^2 := by
      have hpd := AuxiliaryCovariance.finite_reachability_gram_positive F c B hreach
      simpa only [star_trivial,AuxiliaryCovariance.finite_reachability_quadratic] using hpd.2 x hx
    exact lt_of_lt_of_le hb ((impulse_projection_square_summable _ hg x).sum_le_tsum
      (Finset.range B) (fun _ _=>sq_nonneg _))



theorem transformed_impulse_summable {m : ℕ} (g : ℕ → Vec m)
    (hg : ∀ i, Summable (fun n=>|g n i|)) (U : Mat m) :
    ∀ i, Summable (fun n=>|(U *ᵥg n) i|) := by
  intro i
  refine Summable.of_nonneg_of_le (fun _=>abs_nonneg _)
    ?_ (summable_sum (s:=Finset.univ) (fun j _=>(hg j).mul_left |U i j|))
  intro n
  simpa only [Matrix.mulVec,dotProduct,abs_mul] using
    Finset.abs_sum_le_sum_abs (fun j=>U i j*g n j) Finset.univ

theorem impulse_covariance_transform {m : ℕ} (g : ℕ → Vec m)
    (hg : ∀ i, Summable (fun n=>|g n i|)) (U : Mat m) :
    impulseCovariance (fun n=>U *ᵥg n)=U*impulseCovariance g*Uᵀ := by
  ext i j
  have hs (a b : Fin m) : Summable (fun n=>U i a*(g n a*g n b)*U j b) :=
    ((l1_coordinate_product g hg a b).mul_left (U i a)).mul_right (U j b)
  change (∑'n,(U *ᵥg n) i*(U *ᵥg n) j)=_
  calc
    _=∑'n,∑a,∑b,U i a*(g n a*g n b)*U j b := by
      apply tsum_congr
      intro n
      simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      ring
    _=∑a,∑b,U i a*(∑'n,g n a*g n b)*U j b := by
      rw [Summable.tsum_finsetSum (fun a _=>summable_sum (fun b _=>hs a b))]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Summable.tsum_finsetSum (fun b _=>hs a b)]
      simp only [tsum_mul_left,tsum_mul_right]
    _=_ := by
      simp only [Matrix.mul_apply,Matrix.transpose_apply,impulseCovariance,Finset.sum_mul]
      rw [Finset.sum_comm]

theorem impulse_covariance_limit {m : ℕ} (g : ℕ → Vec m)
    (hg : ∀ i, Summable (fun n=>|g n i|)) :
    Filter.Tendsto (fun n=>∑a∈Finset.range n,vecMulVec (g a) (g a))
      Filter.atTop (nhds (impulseCovariance g)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa only [Matrix.sum_apply,Matrix.vecMulVec,impulseCovariance] using
    (l1_coordinate_product g hg i j).hasSum.tendsto_sum_nat



theorem companion_geometric_decay {q : ℕ} (b : Vec (q+1))
    (hmin : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0) :
    ∃ C ρ : ℝ,0<C ∧ 0<ρ ∧ ρ<1 ∧ ∀ x : Vec (q+1),∀n : ℕ,
      ‖WithLp.toLp 2 ((companionMatrix b)^n *ᵥx)‖≤C*ρ^n*coordinateAbs x := by
  obtain ⟨C,ρ,hC,hρ,hρ1,hlow,hup,hstep⟩:=companion_strict_norm b hmin
  refine ⟨C,ρ,by linarith,hρ,hρ1,?_⟩
  intro x n
  have hind : ∀n,companionNorm b hmin (companionOrbit b x n)≤ρ^n*companionNorm b hmin x := by
    intro n
    induction n with
    | zero => simp only [companionOrbit,pow_zero,one_mul];exact le_rfl
    | succ n ih =>
      change companionNorm b hmin (inputCompanion b (companionOrbit b x n))≤_
      calc _≤ρ*companionNorm b hmin (companionOrbit b x n):=hstep _
           _≤ρ*(ρ^n*companionNorm b hmin x):=mul_le_mul_of_nonneg_left ih hρ.le
           _=_:=by rw [pow_succ'];ring
  rw [companion_power_action]
  exact (hlow _).trans ((hind n).trans (by
    have h:ρ^n*companionNorm b hmin x≤ρ^n*(C*coordinateAbs x):=
      mul_le_mul_of_nonneg_left (hup x) (pow_nonneg hρ.le n)
    nlinarith))



theorem signed_whitened_companion {q : ℕ} (b : Vec (q+1)) (hb : b 0≠0)
    (hmin : ∀ z : ℂ,‖z‖≤1 → ((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0)
    (v : ℝ) (hv : 0<v) :
    ∃W : Mat (q+1),IsUnit W ∧
      let U:Mat (q+1):= -W
      let F:Mat (q+1):=conjugateState U (companionMatrix b)
      let c:Vec (q+1):=U *ᵥinputImpulse b
      (∀ x : Vec (q+1),(∀ a <q+1,x ⬝ᵥ(F^a *ᵥc)=0) → x=0) ∧
      (∀ i, Summable (fun n=>|(F^n *ᵥc) i|)) ∧
      v • impulseCovariance (fun n=>F^n *ᵥc)=1 ∧
      Filter.Tendsto (fun n=>v • (∑a∈Finset.range n,vecMulVec (F^a *ᵥc) (F^a *ᵥc)))
        Filter.atTop (nhds (1:Mat (q+1))) ∧
      ∀(Ω : Type*) (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω),
      linearNoiseRun F c w (n+1) ω= -(W *ᵥfirKnownRegressor
        (Polynomial.ofFn (q+1) b) (fun i=>w i ω) (q+1) n) := by
  let g:=fun n=>(companionMatrix b)^n *ᵥinputImpulse b
  have hg : ∀ i, Summable (fun n=>|g n i|):=companion_impulse_summable b hmin
  have hpd := reachable_impulse_covariance_positive (companionMatrix b) (inputImpulse b) hg
    (q+1) (companion_finite_reachability b hb)
  obtain ⟨W,hW,hwhite⟩:=SourceWeak.exists_covariance_whitening (q+1) (v • impulseCovariance g) (hpd.smul hv)
  refine ⟨W,hW,?_⟩
  dsimp only
  have he (n : ℕ) : (conjugateState (-W) (companionMatrix b))^n *ᵥ((-W) *ᵥinputImpulse b)=(-W) *ᵥg n :=
    conjugate_power (-W) (companionMatrix b) hW.neg (inputImpulse b) n
  have hgs : ∀ i, Summable (fun n=>|((conjugateState (-W) (companionMatrix b))^n *ᵥ((-W) *ᵥinputImpulse b)) i|):=by
    simpa only [he] using transformed_impulse_summable g hg (-W)
  have hcov : v • impulseCovariance
      (fun n=>(conjugateState (-W) (companionMatrix b))^n *ᵥ((-W) *ᵥinputImpulse b))=1:=by
    simp_rw [he]
    rw [impulse_covariance_transform g hg (-W)]
    simpa only [Matrix.transpose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,
      Matrix.mul_smul,Matrix.smul_mul] using hwhite
  refine ⟨conjugate_reachability (-W) (companionMatrix b) hW.neg (inputImpulse b)
    (q+1) (companion_finite_reachability b hb),hgs,hcov,?_,?_⟩
  · simpa only [hcov] using (impulse_covariance_limit _ hgs).const_smul v
  · intro Ω w n ω
    rw [conjugate_actual_run (-W) (companionMatrix b) hW.neg,
      actual_inverse_lag_run b hb,Matrix.neg_mulVec]

theorem polynomial_companion_realization {q : ℕ} (B : Polynomial ℝ) (hdegree : B.natDegree<q+1)
    (hmin : ∀ z : ℂ,‖z‖≤1 → (B.map Complex.ofRealHom).eval z≠0) (v : ℝ) (hv : 0<v) :
    ∃W : Mat (q+1),IsUnit W ∧
      let b:=Polynomial.toFn (q+1) B
      let U:Mat (q+1):= -W
      let F:=conjugateState U (companionMatrix b)
      let c:=U *ᵥinputImpulse b
      (∀ x : Vec (q+1),(∀ a <q+1,x ⬝ᵥ(F^a *ᵥc)=0) → x=0) ∧
      (∀ i, Summable (fun n=>|(F^n *ᵥc) i|)) ∧
      v • impulseCovariance (fun n=>F^n *ᵥc)=1 ∧
      Filter.Tendsto (fun n=>v • (∑a∈Finset.range n,vecMulVec (F^a *ᵥc) (F^a *ᵥc)))
        Filter.atTop (nhds (1:Mat (q+1))) ∧
      ∀(Ω : Type*) (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω),
      linearNoiseRun F c w (n+1) ω= -(W *ᵥfirKnownRegressor B (fun i=>w i ω) (q+1) n) := by
  have hp : Polynomial.ofFn (q+1) (Polynomial.toFn (q+1) B)=B:=
    Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hdegree
  have hb : Polynomial.toFn (q+1) B 0≠0:=by
    have hz:=hmin 0 (by simp)
    simpa [Polynomial.toFn,←Polynomial.coeff_zero_eq_eval_zero] using hz
  have hm : ∀ z : ℂ,‖z‖≤1 →
      ((Polynomial.ofFn (q+1) (Polynomial.toFn (q+1) B)).map Complex.ofRealHom).eval z≠0:=by
    simpa only [hp] using hmin
  simpa only [hp] using signed_whitened_companion (Polynomial.toFn (q+1) B) hb hm v hv



open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory

theorem actual_projected_covariance_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    {m : ℕ} (F : Mat m) (c : Vec m)
    (hg : ∀ i, Summable (fun n=>|(F^n *ᵥc) i|)) (v : ℝ) (hv : 0≤v)
    (hnorm : v • impulseCovariance (fun n=>F^n *ᵥc)=1)
    (w : ℕ → Ω → ℝ) (hw : ∀ i, StronglyMeasurable[ℱ (i+1)] (w i))
    (hw2 : ∀ i, MemLp (w i) 2 μ) (hmean : ∀ i, μ[w i|ℱ i]=ᵐ[μ] fun _=>0)
    (hvar : ∀ i, μ[(fun ω=>w i ω*w i ω)|ℱ i]=ᵐ[μ] fun _=>v) (x : Vec m) :
    ∀ᵐ ω ∂μ,Filter.Tendsto
      (fun n=>μ[(fun ω=>(x ⬝ᵥlinearNoiseRun F c w n ω)^2)|ℱ 0] ω)
      Filter.atTop (nhds (x ⬝ᵥx)) := by
  have hn (n : ℕ) := AuxiliaryCovariance.actual_noise_history_conditional_square
    μ ℱ F c x w hw hw2 hmean v hv hvar 0 n (fun _=>0) measurable_const (by simp)
  have he (n : ℕ) : μ[(fun ω=>(x ⬝ᵥlinearNoiseRun F c w n ω)^2)|ℱ 0]=ᵐ[μ]
      fun _=>v*∑a∈Finset.range n,(x ⬝ᵥ(F^a *ᵥc))^2:=by
    simpa only [zero_add,linearNoiseRun,Matrix.mulVec_zero,dotProduct_zero,add_zero,
      zero_pow (by norm_num:2≠0),zero_add] using hn n
  have hall : ∀ᵐω∂μ,∀n,μ[(fun ω=>(x ⬝ᵥlinearNoiseRun F c w n ω)^2)|ℱ 0] ω=
      v*∑a∈Finset.range n,(x ⬝ᵥ(F^a *ᵥc))^2:=ae_all_iff.mpr he
  have hvalue : v*(∑'n,(x ⬝ᵥ(F^n *ᵥc))^2)=x ⬝ᵥx:=by
    rw [←impulse_covariance_quadratic _ hg]
    calc v*(x ⬝ᵥ(impulseCovariance (fun n=>F^n *ᵥc) *ᵥx))=
        x ⬝ᵥ((v • impulseCovariance (fun n=>F^n *ᵥc)) *ᵥx):=by
          simp only [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
         _=x ⬝ᵥx:=by rw [hnorm,Matrix.one_mulVec]
  have ht:=((impulse_projection_square_summable _ hg x).hasSum.tendsto_sum_nat).const_mul v
  rw [hvalue] at ht
  filter_upwards [hall] with ω hω
  exact ht.congr (fun n=>(hω n).symm)

end GramCov.CanonicalNoise
