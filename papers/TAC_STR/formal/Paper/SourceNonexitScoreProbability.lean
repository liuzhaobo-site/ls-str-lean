import Paper.SourceActualGoodMeasurable
import Paper.SourceB3Conditional
set_option autoImplicit false
set_option maxHeartbeats 16000000
open Matrix MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators MatrixOrder
namespace GramCov.Nonexit
open GramCov.RLS GramCov.LocalEnergy GramCov.FrozenTracking Paper002.Moment

/-- The actual first exit on the B3 comparison event forces a large actual score. The probability estimate is A4 with its genuine predictable row test, including the exit-causing update. -/
theorem source_actual_nonexit_score_probability (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (Smap : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : Mat m) (hbij : Function.Bijective (GramCov.FrozenDerivative.actualParameterMap p (q+1) m k Ac Bc Smap W))
    (hmin : ∀z : ℂ,‖z‖≤1→((Paper002.Moment.BurstWindow.impulseInputPolynomial p q truth).map Complex.ofRealHom).eval z≠0)
    (Y c0 c1 C1 s Cs δ : ℝ) (hY : 0≤Y) (hc1 : 0<c1) (hc01 : c0≤c1) (hC1 : 0≤C1)
    (hs : 2<s) (hCs : 0≤Cs) (hδ : 0<δ) :
    ∃Q : ℝ,0<Q ∧ ∀{Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (F : Filtration ℕ mΩ) (s₀ : Ω→Paper002.ClosedState p q) (_hs₀ : Measurable[F 0] s₀)
      (r w : ℕ→Ω→ℝ) (_hr : ∀j,Measurable[F 0] (r j)) (_hrb : ∀j ω,|r j ω|≤Y)
      (_hw : ∀j,Measurable[F (j+1)] (w j)) (_hI : ∀ω,(s₀ ω).1.2.PosDef)
      (L H : Ω→ℝ) (_hLm : Measurable[F 0] L) (_hHm : Measurable[F 0] H)
      (_hL : ∀ω,1≤L ω) (_hH : ∀ω,L ω≤H ω) (G : Set Ω) (_hG : MeasurableSet G),
      let Γ:=sourceCoordinateMatrix p q m k Ac Bc Smap W
      let run:=fun n ω=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
      let e:=fun n ω=>GramCov.FrozenTracking.coordinateVector (GramCov.FrozenTracking.canonicalError p q m k truth (run n ω).1.1 Ac Bc Smap W hbij)
      let M:=fun n ω=>Γᵀ*(run n ω).1.2*Γ
      let rr:=fun n ω=>Γᵀ*ᵥPaper002.closedPhi p q (GramCov.FrozenTracking.fixedStateRun p q truth truth (fun j=>r j ω) 0 n) (r n ω)
      let P:=strongEmbedding m (k+1)*(strongEmbedding m (k+1))ᵀ
      let B:=fun n ω=>referenceEnvelope (Γᵀ*(s₀ ω).1.2*Γ) P (fun j=>rr j ω) (H ω) n
      let good:=fun n ω=>‖WithLp.toLp 2 (e n ω)‖<δ ∧ ∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(B n ω*ᵥx))≤x ⬝ᵥ(M n ω*ᵥx)
      (∀ω x,L ω*Paper002.coordinateSquare x≤x ⬝ᵥ((Γᵀ*(s₀ ω).1.2*Γ)*ᵥx))→
      (∀ω,Paper002.energy (s₀ ω).1.2 ((s₀ ω).1.1-truth)/L ω≤δ^2/16)→
      (∀ω∈G,∀N : ℕ,(∀j<N,good j ω)→c1 • B N ω≤M N ω ∧ M N ω≤C1 • B N ω)→
      (∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,Paper002.positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal Cs)→
      MeasurableSet {ω|∃N : ℕ,¬good N ω} ∧
      μ[(G∩{ω|∃N : ℕ,¬good N ω}).indicator (fun _=>(1:ℝ))|F 0]≤ᵐ[μ]
        fun ω=>Q*C1^(s/2)*((L ω)^(1-s/2)+(1+Real.log (1+H ω/L ω))*(L ω)^(-(s/2))) := by
  classical
  obtain ⟨Q,hQ,hscore⟩:=source_actual_closed_score_tail p q m k truth Ac Bc Smap W hbij hmin Y c1 s Cs (δ/2) hY hc1 hs hCs (by positivity)
  refine ⟨Q,hQ,?_⟩
  intro Ω mΩ μ inst F s₀ hs₀ r w hr hrb hw hI L H hLm hHm hL hH G hG
  dsimp only
  let Γ:=sourceCoordinateMatrix p q m k Ac Bc Smap W
  let run:=fun n ω=>Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) n
  let e:=fun n ω=>GramCov.FrozenTracking.coordinateVector (GramCov.FrozenTracking.canonicalError p q m k truth (run n ω).1.1 Ac Bc Smap W hbij)
  let M:=fun n ω=>Γᵀ*(run n ω).1.2*Γ
  let rr:=fun n ω=>Γᵀ*ᵥPaper002.closedPhi p q (GramCov.FrozenTracking.fixedStateRun p q truth truth (fun j=>r j ω) 0 n) (r n ω)
  let E:=strongEmbedding m (k+1)
  let P:=E*Eᵀ
  let B:=fun n ω=>referenceEnvelope (Γᵀ*(s₀ ω).1.2*Γ) P (fun j=>rr j ω) (H ω) n
  let good:=fun n ω=>‖WithLp.toLp 2 (e n ω)‖<δ ∧ ∀x : Vec (m+(k+1)),c0*(x ⬝ᵥ(B n ω*ᵥx))≤x ⬝ᵥ(M n ω*ᵥx)
  let τ:=firstFailure good
  intro hprior hentry hcompare hmean hhigh
  have hgood (N : ℕ) : MeasurableSet[F N] {ω|good N ω}:=source_actual_local_good_measurable F p q m k truth Ac Bc Smap W hbij s₀ hs₀ r w hr hw H hHm δ c0 N
  have hτ (N : ℕ) : MeasurableSet[F N] {ω|τ ω≤(N:WithTop ℕ)}:=first_failure_stopping F good hgood N
  have hpred (N : ℕ) (ω : Ω) (hN : (N:WithTop ℕ)≤τ ω) : ∀j<N,good j ω:=(first_failure_prefix good ω N).mp hN
  have hb:=hscore μ F s₀ hs₀ r w hr hrb hw hI L H hLm hHm hL hH G hG τ hτ C1 hC1 hprior
    (fun N ω hN hω=>(hcompare ω hω N (hpred N ω hN)).1)
    (fun N ω hN hω=>(hcompare ω hω N (hpred N ω hN)).2) hmean hhigh
  dsimp only at hb
  let Bad:={ω|∃N : ℕ,¬good N ω}
  let Score:={ω|∃N : ℕ,(N:WithTop ℕ)≤τ ω ∧ ω∈G ∧ δ/2≤‖WithLp.toLp 2 ((M N ω)⁻¹*ᵥ(∑j∈Finset.range N,w j ω • (Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j)))‖}
  have hBad : MeasurableSet Bad:=by
    simp only [Bad,Set.setOf_exists]
    exact MeasurableSet.iUnion (fun N=>(F.le N) _ (hgood N).compl)
  have hPs : Pᵀ=P:=by simp only [P,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hPi : P*P=P:=by
    change (E*Eᵀ)*(E*Eᵀ)=E*Eᵀ
    rw [Matrix.mul_assoc,←Matrix.mul_assoc Eᵀ E Eᵀ,strong_embedding_isometry,Matrix.one_mul]
  have hA (ω : Ω) : (Γᵀ*(s₀ ω).1.2*Γ).PosDef:=rectangular_congruence_positive Γ (s₀ ω).1.2 (hI ω) (source_coordinate_bijective p q m k Ac Bc Smap W hbij).1
  have hB (N : ℕ) (ω : Ω) : (B N ω).PosDef:=reference_envelope_positive _ P (hA ω) hPs hPi _ (H ω) (zero_lt_one.trans_le ((hL ω).trans (hH ω))) N
  have hsub : G∩Bad⊆Score:=by
    rintro ω ⟨hGω,hbad⟩
    obtain ⟨N,hτN,hbadN,hpre⟩:=first_failure_attained good ω hbad
    have hc:=hcompare ω hGω N hpre
    have hc0 (x : Vec (m+(k+1))) : c0*(x ⬝ᵥ(B N ω*ᵥx))≤x ⬝ᵥ(M N ω*ᵥx):=by
      have hx : star x=x:=by ext i;simp
      have hh:=((Matrix.le_iff.mp hc.1).2 x)
      change 0≤star x ⬝ᵥ((M N ω-c1 • B N ω)*ᵥx) at hh
      rw [hx] at hh
      simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul] at hh
      have hbq : 0≤x ⬝ᵥ(B N ω*ᵥx):=by simpa only [hx] using (hB N ω).posSemidef.2 x
      exact (mul_le_mul_of_nonneg_right hc01 hbq).trans (by linarith only [hh])
    have he : δ≤‖WithLp.toLp 2 (e N ω)‖:=le_of_not_gt (fun he=>hbadN ⟨he,hc0⟩)
    have hn:=source_coordinate_normal_bound p q m k truth Ac Bc Smap W hbij (s₀ ω) (hI ω) (fun j=>r j ω) (fun j=>w j ω) (L ω) δ (zero_lt_one.trans_le (hL ω)) hδ (hprior ω) (hentry ω) N
    refine ⟨N,by rw [←hτN],hGω,?_⟩
    dsimp only at hn
    change ‖WithLp.toLp 2 (e N ω)‖≤δ/4+‖WithLp.toLp 2 ((M N ω)⁻¹*ᵥ(∑j∈Finset.range N,w j ω • (Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun i=>r i ω) (fun i=>w i ω) j)))‖ at hn
    linarith only [hn,he,hδ]
  have hScore : MeasurableSet Score:=by
    simp only [Score,Set.setOf_exists,Set.setOf_and]
    apply MeasurableSet.iUnion
    intro N
    have hme:=@fixed_congruence_measurable Ω mΩ _ _ Γ _ ((source_closed_run_adapted F p q truth s₀ hs₀ r w hr hw N).mono (F.le N) le_rfl).fst.snd
    have hphi:=fun j=>(source_coordinate_regressor_adapted F p q (m+(k+1)) truth Γ s₀ hs₀ r w hr hw j).mono (F.le j) le_rfl
    have hsum:=Finset.measurable_sum (Finset.range N) (fun j _=>((hw j).mono (F.le (j+1)) le_rfl).smul (hphi j))
    have hnorm:=euclidean_norm_measurable _ (Paper002.measurable_matrix_mulVec (m+(k+1)) _ _ ((Paper002.measurable_matrix_inverse (m+(k+1))).comp hme) hsum)
    exact (GramCov.matrixmax_physical_stop_test_measurable F τ hτ N).inter (hG.inter (measurableSet_le measurable_const hnorm))
  refine ⟨hBad,?_⟩
  have hind : (G∩Bad).indicator (fun _=>(1:ℝ))≤Score.indicator (fun _=>(1:ℝ)):=by
    intro ω
    by_cases h:ω∈G∩Bad
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (hsub h)]
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _=>zero_le_one) ω
  exact (condExp_mono (m:=F 0) ((integrable_const (μ:=μ) (1:ℝ)).indicator (hG.inter hBad)) ((integrable_const (μ:=μ) (1:ℝ)).indicator hScore) (ae_of_all μ hind)).trans hb

end GramCov.Nonexit
