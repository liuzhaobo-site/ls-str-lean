import Paper.MatrixMaxRandom
import Paper.SourceNonexitClosure
import Paper.LeverageComponents
import Paper.StoppedNoiseConsequences
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Matrix MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators MatrixOrder
namespace GramCov.Nonexit
open GramCov.RLS

local instance testedMatrixMeasurableAdd (d : ℕ) : MeasurableAdd₂ (Mat d) :=
  inferInstanceAs (MeasurableAdd₂ (Fin d→Fin d→ℝ))

local instance testedMatrixMeasurableSub (d : ℕ) : MeasurableSub₂ (Mat d) :=
  inferInstanceAs (MeasurableSub₂ (Fin d→Fin d→ℝ))

/-- Each proposed row is tested against the next original information envelope before the next innovation. -/
noncomputable def testedGram {Ω : Type*} {d : ℕ} (v : ℕ→Ω→Vec d)
    (B : ℕ→Ω→Mat d) (K : ℝ) (keep : ℕ→Ω→Prop) (N : ℕ) (ω : Ω) : Mat d := by
  classical
  exact Nat.rec 0 (fun n A=>if keep n ω ∧ A+vecMulVec (v n ω) (v n ω)≤K • B (n+1) ω
    then A+vecMulVec (v n ω) (v n ω) else A) N

noncomputable def testedRow {Ω : Type*} {d : ℕ} (v : ℕ→Ω→Vec d)
    (B : ℕ→Ω→Mat d) (K : ℝ) (keep : ℕ→Ω→Prop) (N : ℕ) (ω : Ω) : Vec d := by
  classical
  exact if keep N ω ∧ testedGram v B K keep N ω+vecMulVec (v N ω) (v N ω)≤K • B (N+1) ω then v N ω else 0

theorem tested_gram_step {Ω : Type*} {d : ℕ} (v : ℕ→Ω→Vec d)
    (B : ℕ→Ω→Mat d) (K : ℝ) (keep : ℕ→Ω→Prop) (N : ℕ) (ω : Ω) :
    testedGram v B K keep (N+1) ω=testedGram v B K keep N ω+
      vecMulVec (testedRow v B K keep N ω) (testedRow v B K keep N ω) := by
  classical
  simp only [testedGram,testedRow]
  split_ifs <;> simp

theorem tested_gram_sum {Ω : Type*} {d : ℕ} (v : ℕ→Ω→Vec d)
    (B : ℕ→Ω→Mat d) (K : ℝ) (keep : ℕ→Ω→Prop) (N : ℕ) (ω : Ω) :
    testedGram v B K keep N ω=∑j∈Finset.range N,vecMulVec (testedRow v B K keep j ω) (testedRow v B K keep j ω) := by
  induction N with
  | zero=>simp [testedGram]
  | succ N ih=>rw [tested_gram_step,ih,Finset.sum_range_succ]

theorem tested_gram_budget {Ω : Type*} {d : ℕ} (v : ℕ→Ω→Vec d)
    (B : ℕ→Ω→Mat d) (K : ℝ) (hK : 0≤K) (keep : ℕ→Ω→Prop)
    (hB0 : ∀ω,(B 0 ω).PosSemidef) (hmono : ∀ω,Monotone (fun n=>B n ω)) (N : ℕ) (ω : Ω) :
    testedGram v B K keep N ω≤K • B N ω := by
  classical
  induction N with
  | zero=>simpa only [testedGram,Nat.rec_zero] using ((hB0 ω).smul hK).nonneg
  | succ N ih=>
    change (if keep N ω ∧ testedGram v B K keep N ω+vecMulVec (v N ω) (v N ω)≤K • B (N+1) ω
      then testedGram v B K keep N ω+vecMulVec (v N ω) (v N ω) else testedGram v B K keep N ω)≤_
    split_ifs with h
    · exact h.2
    · exact ih.trans (GramCov.matrix_smul_mono _ _ K hK (hmono ω (Nat.le_succ N)))

/-- On the source upper comparison, every row through the update that causes exit passes the original next-envelope test. -/
theorem tested_rows_agree_before {Ω : Type*} {d : ℕ} (v : ℕ→Ω→Vec d)
    (B : ℕ→Ω→Mat d) (K : ℝ) (keep : ℕ→Ω→Prop) (ω : Ω) (N : ℕ)
    (hkeep : ∀j<N,keep j ω)
    (hupper : ∀j<N,(∑i∈Finset.range (j+1),vecMulVec (v i ω) (v i ω))≤K • B (j+1) ω) :
    ∀j<N,testedRow v B K keep j ω=v j ω := by
  classical
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih=>
    have hprev : testedGram v B K keep j ω=∑i∈Finset.range j,vecMulVec (v i ω) (v i ω):=by
      rw [tested_gram_sum]
      exact Finset.sum_congr rfl (fun i hi=>by rw [ih i (Finset.mem_range.mp hi) (lt_trans (Finset.mem_range.mp hi) hj)])
    have htest : testedGram v B K keep j ω+vecMulVec (v j ω) (v j ω)≤K • B (j+1) ω:=by
      rw [hprev,←Finset.sum_range_succ]
      exact hupper j hj
    simp only [testedRow,if_pos (And.intro (hkeep j hj) htest)]

theorem row_outer_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (v : Ω→Vec d) (hv : Measurable v) : Measurable (fun ω=>vecMulVec (v ω) (v ω)) := by
  change Measurable (fun ω (i : Fin d) (j : Fin d)=>v ω i*v ω j)
  exact measurable_pi_lambda _ (fun i=>measurable_pi_lambda _ (fun j=>
    ((measurable_pi_apply i).comp hv).mul ((measurable_pi_apply j).comp hv)))

theorem tested_gram_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (F : Filtration ℕ mΩ) (v : ℕ→Ω→Vec d) (B : ℕ→Ω→Mat d) (K : ℝ) (keep : ℕ→Ω→Prop)
    (hv : ∀n,Measurable[F n] (v n)) (hB : ∀n,Measurable[F 0] (B n))
    (hkeep : ∀n,MeasurableSet[F n] {ω|keep n ω}) (N : ℕ) :
    Measurable[F N] (testedGram v B K keep N) := by
  classical
  induction N with
  | zero=>exact measurable_const
  | succ N ih=>
    letI : MeasurableSpace Ω:=F N
    have hV:=row_outer_measurable (v N) (hv N)
    have hbound:Measurable (fun ω=>K • B (N+1) ω):=((hB (N+1)).mono (F.mono (Nat.zero_le N)) le_rfl).const_smul K
    have he : {ω|testedGram v B K keep N ω+vecMulVec (v N ω) (v N ω)≤K • B (N+1) ω}=
        {ω|¬testedGram v B K keep N ω+vecMulVec (v N ω) (v N ω)-K • B (N+1) ω≤0}ᶜ:=by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_compl_iff,not_not,sub_nonpos]
    have htest:MeasurableSet {ω|testedGram v B K keep N ω+vecMulVec (v N ω) (v N ω)≤K • B (N+1) ω}:=by
      rw [he]
      exact (GramCov.matrix_order_failure_measurable _ ((ih.add hV).sub hbound) 0).compl
    have hm : Measurable (fun ω=>if keep N ω ∧ testedGram v B K keep N ω+vecMulVec (v N ω) (v N ω)≤K • B (N+1) ω
        then testedGram v B K keep N ω+vecMulVec (v N ω) (v N ω) else testedGram v B K keep N ω):=
      (ih.add hV).ite ((hkeep N).inter htest) ih
    exact hm.mono (F.mono (Nat.le_succ N)) le_rfl

theorem tested_row_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (F : Filtration ℕ mΩ) (v : ℕ→Ω→Vec d) (B : ℕ→Ω→Mat d) (K : ℝ) (keep : ℕ→Ω→Prop)
    (hv : ∀n,Measurable[F n] (v n)) (hB : ∀n,Measurable[F 0] (B n))
    (hkeep : ∀n,MeasurableSet[F n] {ω|keep n ω}) (N : ℕ) :
    Measurable[F N] (testedRow v B K keep N) := by
  classical
  letI : MeasurableSpace Ω:=F N
  have hA:=@tested_gram_predictable Ω mΩ d F v B K keep hv hB hkeep N
  have hV:=row_outer_measurable (v N) (hv N)
  have hbound:Measurable (fun ω=>K • B (N+1) ω):=((hB (N+1)).mono (F.mono (Nat.zero_le N)) le_rfl).const_smul K
  have he : {ω|testedGram v B K keep N ω+vecMulVec (v N ω) (v N ω)≤K • B (N+1) ω}=
      {ω|¬testedGram v B K keep N ω+vecMulVec (v N ω) (v N ω)-K • B (N+1) ω≤0}ᶜ:=by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_compl_iff,not_not,sub_nonpos]
  have htest:MeasurableSet {ω|testedGram v B K keep N ω+vecMulVec (v N ω) (v N ω)≤K • B (N+1) ω}:=by
    rw [he]
    exact (GramCov.matrix_order_failure_measurable _ ((hA.add hV).sub hbound) 0).compl
  exact (hv N).ite ((hkeep N).inter htest) measurable_const

theorem tested_retained_stopping {Ω : Type*} {d : ℕ} (v : ℕ→Ω→Vec d)
    (B : ℕ→Ω→Mat d) (K : ℝ) (S : Ω→WithTop ℕ) (j : ℕ) (ω : Ω) :
    Paper002.Moment.FirStoppedScore.retained S (testedRow v B K (fun j ω=>(j:WithTop ℕ)<S ω)) j ω=
      testedRow v B K (fun j ω=>(j:WithTop ℕ)<S ω) j ω := by
  classical
  by_cases h:(j:WithTop ℕ)<S ω
  · simp only [Paper002.Moment.FirStoppedScore.retained,if_pos h]
  · simp only [Paper002.Moment.FirStoppedScore.retained,testedRow,h,false_and,if_false]

/-- Actual next-envelope testing discharges A.4's global retained-Gram premise, while the original stopped upper comparison guarantees exact score agreement through the exit-causing update. -/
theorem source_tested_matrixmax_random (d : ℕ) (C cS cB s Cs ε : ℝ)
    (hC : 0≤C) (hcS : 0<cS) (hcB : 0<cB) (hs : 2<s) (hCs : 0≤Cs) (hε : 0<ε) :
    ∃ Q : ℝ,0<Q ∧ ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
        (F : Filtration ℕ mΩ) (L H : Ω → ℝ)
        (_hLm : Measurable[F 0] L) (_hHm : Measurable[F 0] H)
        (_hL : ∀ ω,1≤L ω) (_hH : ∀ ω,L ω≤H ω) (B : ℕ → Ω → Mat d)
        (_hBm : ∀ t,Measurable[F 0] (B t)) (_hmono : ∀ ω,Monotone (fun t => B t ω))
        (_hLbound : ∀ ω,(L ω) • (1:Mat d)≤B 0 ω)
        (_hupper : ∀ t ω,B t ω≤B 0 ω+(C*(t:ℝ)) • (1:Mat d))
        (_hlower : ∀ (t : ℕ) ω,(cB*(L ω+Real.log (1+(t:ℝ)/H ω))) • (1:Mat d)≤B t ω)
        (I : ℕ → Ω → Mat d) (_hIm : ∀ t,Measurable (I t))
        (G : Set Ω) (_hG : MeasurableSet G) (S : Ω → WithTop ℕ)
        (_hS : ∀ (n : ℕ),MeasurableSet {ω | (n:WithTop ℕ)≤S ω})
        (_hStop : ∀n,MeasurableSet[F n] {ω | S ω≤(n:WithTop ℕ)})
        (_hBI : ∀ (t : ℕ) ω,(t:WithTop ℕ)≤S ω → ω∈G → cS • B t ω≤I t ω)
        (v : ℕ → Ω → Vec d) (_hv : ∀ j,Measurable[F j] (v j))
        (w : ℕ → Ω → ℝ) (_hw : ∀ j,Measurable[F (j+1)] (w j)) (K : ℝ) (_hK : 0≤K)
        (_hupperGram : ∀ (t : ℕ) (ω : Ω),(t:WithTop ℕ)≤S ω→ω∈G→
          (∑j∈Finset.range t,vecMulVec (v j ω) (v j ω))≤K • B t ω)
        (_hmean : ∀ j,μ[w j|F j]=ᵐ[μ] fun _ => 0)
        (_hhigh : ∀ j,Paper002.positiveConditionalMoment (F j) μ
          (fun ω => ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ] fun _ => ENNReal.ofReal Cs),
        μ[({ω | ∃ t : ℕ,(t:WithTop ℕ)≤S ω ∧ ω∈G ∧
          ε≤‖WithLp.toLp 2 ((I t ω)⁻¹ *ᵥ (∑j∈Finset.range t,w j ω • v j ω))‖}).indicator
          (fun _ => (1:ℝ)) | F 0]≤ᵐ[μ]
          fun ω => Q*K^(s/2)*((L ω)^(1-s/2)+(1+Real.log (1+H ω/L ω))*(L ω)^(-(s/2))) := by
  classical
  obtain ⟨Q,hQ,hbound⟩:=GramCov.source_matrixmax_random_all_dimensions d C cS cB s Cs ε hC hcS hcB hs hCs hε
  refine ⟨Q,hQ,?_⟩
  intro Ω mΩ μ inst F L H hLm hHm hL hH B hBm hmono hLbound hupper hlower I hIm G hG S hS hStop hBI v hv w hw K hK hupperGram hmean hhigh
  let keep:=fun (j : ℕ) (ω : Ω)=>(j:WithTop ℕ)<S ω
  let vr:=testedRow v B K keep
  have hkeep (j : ℕ) : MeasurableSet[F j] {ω|keep j ω}:=by
    simpa only [keep,Set.compl_setOf,not_le] using (hStop j).compl
  have hvr (j : ℕ) : Measurable[F j] (vr j):=tested_row_predictable F v B K keep hv hBm hkeep j
  have hret (j : ℕ) : Measurable[F j] (Paper002.Moment.FirStoppedScore.retained S vr j):=by
    have he : Paper002.Moment.FirStoppedScore.retained S vr j=vr j:=funext (fun ω=>tested_retained_stopping v B K S j ω)
    rw [he]
    exact hvr j
  have hBzero (ω : Ω) : (B 0 ω).PosSemidef:=
    (GramCov.matrixmax_posdef_of_lower 1 (B 0 ω) Matrix.PosDef.one (L ω)
      (zero_lt_one.trans_le (hL ω)) (hLbound ω)).posSemidef
  have hbudget (t : ℕ) (ω : Ω) : (∑j∈Finset.range t,vecMulVec (Paper002.Moment.FirStoppedScore.retained S vr j ω)
      (Paper002.Moment.FirStoppedScore.retained S vr j ω))≤K • B t ω:=by
    simp only [vr,keep,tested_retained_stopping]
    rw [←tested_gram_sum]
    exact tested_gram_budget v B K hK keep hBzero hmono t ω
  let wp:=fun j=>w (j-1)
  have hwp (j : ℕ) : wp (j+1)=w j:=by dsimp only [wp];rw [Nat.add_sub_cancel]
  have hb:=hbound μ F L H hLm hHm hL hH B hBm hmono hLbound hupper hlower I hIm G hG S hS hBI vr hvr hret wp
    (fun j=>by simpa only [hwp] using hw j) K hK hbudget
    (fun j=>by simpa only [hwp] using hmean j) (fun j=>by simpa only [hwp] using hhigh j)
  have hagree (t : ℕ) (ω : Ω) (ht:(t:WithTop ℕ)≤S ω) (hω:ω∈G) :
      Paper002.Moment.predictableSum vr wp t ω=∑j∈Finset.range t,w j ω • v j ω:=by
    have hrows:=tested_rows_agree_before v B K keep ω t
      (fun j hj=>(WithTop.coe_lt_coe.mpr hj).trans_le ht)
      (fun j hj=>hupperGram (j+1) ω ((WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt hj)).trans ht) hω)
    simp only [Paper002.Moment.predictableSum,hwp]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show vr j ω=v j ω from hrows j (Finset.mem_range.mp hj)]
  have he : {ω | ∃t : ℕ,(t:WithTop ℕ)≤S ω ∧ ω∈G ∧
      ε≤‖WithLp.toLp 2 ((I t ω)⁻¹*ᵥPaper002.Moment.predictableSum vr wp t ω)‖}=
      {ω | ∃t : ℕ,(t:WithTop ℕ)≤S ω ∧ ω∈G ∧
      ε≤‖WithLp.toLp 2 ((I t ω)⁻¹*ᵥ(∑j∈Finset.range t,w j ω • v j ω))‖}:=by
    ext ω
    constructor
    · rintro ⟨t,ht,hω,hb⟩
      exact ⟨t,ht,hω,by simpa only [hagree t ω ht hω] using hb⟩
    · rintro ⟨t,ht,hω,hb⟩
      exact ⟨t,ht,hω,by simpa only [hagree t ω ht hω] using hb⟩
  simpa only [he] using hb

/-- The original reference information clock is monotone, including its logarithmic weak block. -/
theorem original_reference_envelope_monotone {d : ℕ} (A P : Mat d)
    (hP : P.PosSemidef) (hPc : (1-P).PosSemidef) (r : ℕ→Vec d) (H : ℝ) (hH : 0<H) :
    Monotone (GramCov.LocalEnergy.referenceEnvelope A P r H) := by
  apply monotone_nat_of_le_succ
  intro N
  have hlog : Real.log (1+(N:ℝ)/H)≤Real.log (1+((N+1:ℕ):ℝ)/H):=by
    apply Real.log_le_log (by positivity)
    exact add_le_add_left (div_le_div_of_nonneg_right (by norm_cast;omega) hH.le) 1
  have ho : (vecMulVec (r N) (r N)).PosSemidef:=by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (r N)
  apply Matrix.le_iff.mpr
  convert (hP.add ho).add (hPc.smul (sub_nonneg.mpr hlog)) using 1
  simp only [GramCov.LocalEnergy.referenceEnvelope,GramCov.initialReferenceEnvelope,Finset.sum_range_succ,
    Nat.cast_add,Nat.cast_one,add_smul,one_smul,sub_smul]
  abel

/-- The original prior plus strong/weak clock dominates the scalar clock used by A.4, with no condition-number loss. -/
theorem original_reference_envelope_lower {d : ℕ} (A P : Mat d) (hA : A.PosDef)
    (hPs : Pᵀ=P) (hPi : P*P=P) (r : ℕ→Vec d) (H L : ℝ) (hL : 1≤L) (hH : L≤H)
    (hprior : ∀x : Vec d,L*Paper002.coordinateSquare x≤x ⬝ᵥ(A*ᵥx)) (N : ℕ) :
    (L+Real.log (1+(N:ℝ)/H)) • (1:Mat d)≤GramCov.LocalEnergy.referenceEnvelope A P r H N := by
  apply Matrix.le_iff.mpr
  have hB:=GramCov.LocalEnergy.reference_envelope_positive A P hA hPs hPi r H (zero_lt_one.trans_le (hL.trans hH)) N
  have hHp : 0<H:=zero_lt_one.trans_le (hL.trans hH)
  have hlog : 0≤Real.log (1+(N:ℝ)/H):=Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hscalar:=((Matrix.PosSemidef.one (n:=Fin d) (R:=ℝ)).smul (add_nonneg (zero_le_one.trans hL) hlog)).isHermitian
  refine ⟨hB.isHermitian.sub hscalar,?_⟩
  intro x
  have hh:=GramCov.LocalEnergy.reference_envelope_weak_coercivity A P hPs hPi r H L hL hH hprior N x
  have hx : x ⬝ᵥx=Paper002.coordinateSquare x:=by simp only [Paper002.coordinateSquare,dotProduct,pow_two]
  simpa only [star_trivial,Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_smul,smul_eq_mul,hx] using sub_nonneg.mpr hh

/-- Bounded actual reference rows give the original envelope a fixed linear growth bound. -/
theorem original_reference_envelope_upper {d : ℕ} (A P : Mat d)
    (hPc : (1-P).PosSemidef) (r : ℕ→Vec d) (H Br : ℝ) (hH : 1≤H) (_hBr : 0≤Br)
    (hr : ∀j,Paper002.coordinateSquare (r j)≤Br) (N : ℕ) :
    GramCov.LocalEnergy.referenceEnvelope A P r H N≤A+((1+Br)*(N:ℝ)) • (1:Mat d) := by
  have hHp : 0<H:=zero_lt_one.trans_le hH
  have hlog : Real.log (1+(N:ℝ)/H)≤(N:ℝ):=by
    have hh:=Real.log_le_sub_one_of_pos (show 0<1+(N:ℝ)/H by positivity)
    have hd:=div_le_self (Nat.cast_nonneg (α:=ℝ) N) hH
    linarith
  have hgram : (∑j∈Finset.range N,vecMulVec (r j) (r j))≤(Br*(N:ℝ)) • (1:Mat d):=by
    calc
      _≤∑j∈Finset.range N,Br • (1:Mat d):=by
        apply Finset.sum_le_sum
        intro j hj
        apply (GramCov.outer_product_identity_bound (r j)).trans
        apply Matrix.le_iff.mpr
        have hs:=((Matrix.PosSemidef.one (n:=Fin d) (R:=ℝ)).smul (sub_nonneg.mpr (hr j)))
        simpa only [Paper002.coordinateSquare,sub_smul] using hs
      _=_:=by rw [←Finset.sum_smul];simp [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
  apply Matrix.le_iff.mpr
  have hg:=Matrix.le_iff.mp hgram
  convert hg.add (hPc.smul (sub_nonneg.mpr hlog)) using 1
  simp only [GramCov.LocalEnergy.referenceEnvelope,GramCov.initialReferenceEnvelope,sub_smul,smul_sub]
  have he : ((1+Br)*(N:ℝ)) • (1:Mat d)=(N:ℝ) • (1:Mat d)+(Br*(N:ℝ)) • (1:Mat d):=by rw [add_mul,one_mul,add_smul]
  rw [he]
  abel

/-- Apply the tested-row A.4 estimate to the actual source closed loop and original reference envelope, discharging all auxiliary clock, measurability and global retained-budget conditions internally. -/
theorem source_actual_closed_score_tail (p q m k : ℕ) (truth : Paper002.Vec (p+(q+1)))
    (Ac Bc : ℝ[X]) (Smap : (Fin m→ℝ) →ₗ[ℝ] ((Fin p→ℝ)×(Fin (q+1)→ℝ)))
    (W : GramCov.RLS.Mat m) (hbij : Function.Bijective (GramCov.FrozenDerivative.actualParameterMap p (q+1) m k Ac Bc Smap W))
    (hmin : ∀z : ℂ,‖z‖≤1→((Paper002.Moment.BurstWindow.impulseInputPolynomial p q truth).map Complex.ofRealHom).eval z≠0)
    (Y cS s Cs ε : ℝ) (hY : 0≤Y) (hcS : 0<cS) (hs : 2<s) (hCs : 0≤Cs) (hε : 0<ε) :
    ∃Q : ℝ,0<Q ∧ ∀{Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (F : Filtration ℕ mΩ) (s₀ : Ω→Paper002.ClosedState p q) (_hs₀ : Measurable[F 0] s₀)
      (r w : ℕ→Ω→ℝ) (_hr : ∀j,Measurable[F 0] (r j)) (_hrb : ∀j ω,|r j ω|≤Y)
      (_hw : ∀j,Measurable[F (j+1)] (w j))
      (_hI : ∀ω,(s₀ ω).1.2.PosDef) (L H : Ω→ℝ)
      (_hLm : Measurable[F 0] L) (_hHm : Measurable[F 0] H) (_hL : ∀ω,1≤L ω) (_hH : ∀ω,L ω≤H ω)
      (G : Set Ω) (_hG : MeasurableSet G) (τ : Ω→WithTop ℕ)
      (_hτ : ∀n,MeasurableSet[F n] {ω|τ ω≤(n:WithTop ℕ)}) (K : ℝ) (_hK : 0≤K),
      let Γ:=GramCov.LocalEnergy.sourceCoordinateMatrix p q m k Ac Bc Smap W
      let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
      let M:=fun t ω=>Γᵀ*(Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) t).1.2*Γ
      let phi:=fun t ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) t
      let rr:=fun t ω=>Γᵀ*ᵥPaper002.closedPhi p q (GramCov.FrozenTracking.fixedStateRun p q truth truth (fun j=>r j ω) 0 t) (r t ω)
      let ES:=GramCov.LocalEnergy.strongEmbedding m (k+1)
      let B:=fun t ω=>GramCov.LocalEnergy.referenceEnvelope (A0 ω) (ES*ESᵀ) (fun j=>rr j ω) (H ω) t
      (∀ω x,L ω*Paper002.coordinateSquare x≤x ⬝ᵥ(A0 ω*ᵥx))→
      (∀(t : ℕ) ω,(t:WithTop ℕ)≤τ ω→ω∈G→cS • B t ω≤M t ω)→
      (∀(t : ℕ) ω,(t:WithTop ℕ)≤τ ω→ω∈G→M t ω≤K • B t ω)→
      (∀j,μ[w j|F j]=ᵐ[μ]fun _=>0)→
      (∀j,Paper002.positiveConditionalMoment (F j) μ (fun ω=>ENNReal.ofReal (|w j ω|^s))≤ᵐ[μ]fun _=>ENNReal.ofReal Cs)→
      μ[({ω|∃t : ℕ,(t:WithTop ℕ)≤τ ω ∧ ω∈G ∧
        ε≤‖WithLp.toLp 2 ((M t ω)⁻¹*ᵥ(∑j∈Finset.range t,w j ω • phi j ω))‖}).indicator (fun _=>(1:ℝ))|F 0]≤ᵐ[μ]
      fun ω=>Q*K^(s/2)*((L ω)^(1-s/2)+(1+Real.log (1+H ω/L ω))*(L ω)^(-(s/2))) := by
  let Γ:=GramCov.LocalEnergy.sourceCoordinateMatrix p q m k Ac Bc Smap W
  obtain ⟨Br,hBr,hrrbound⟩:=GramCov.LocalEnergy.source_true_reference_coordinate_bound p q (m+(k+1)) truth hmin Γ Y hY
  obtain ⟨Q,hQ,hscore⟩:=source_tested_matrixmax_random (m+(k+1)) (1+Br) cS 1 s Cs ε (by positivity) hcS zero_lt_one hs hCs hε
  refine ⟨Q,hQ,?_⟩
  intro Ω mΩ μ inst F s₀ hs₀ r w hr hrb hw hI L H hLm hHm hL hH G hG τ hτ K hK
  dsimp only
  let A0:=fun ω=>Γᵀ*(s₀ ω).1.2*Γ
  let M:=fun t ω=>Γᵀ*(Paper002.closedRun p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) t).1.2*Γ
  let phi:=fun t ω=>Γᵀ*ᵥPaper002.closedTrajectory p q truth (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) t
  let rr:=fun t ω=>Γᵀ*ᵥPaper002.closedPhi p q (GramCov.FrozenTracking.fixedStateRun p q truth truth (fun j=>r j ω) 0 t) (r t ω)
  let ES:=GramCov.LocalEnergy.strongEmbedding m (k+1)
  let P:=ES*ESᵀ
  let B:=fun t ω=>GramCov.LocalEnergy.referenceEnvelope (A0 ω) P (fun j=>rr j ω) (H ω) t
  intro hprior hlower hupper hmean hhigh
  have hPs : Pᵀ=P:=by simp only [P,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hPi : P*P=P:=by
    change (ES*ESᵀ)*(ES*ESᵀ)=ES*ESᵀ
    rw [Matrix.mul_assoc,←Matrix.mul_assoc ESᵀ ES ESᵀ,GramCov.LocalEnergy.strong_embedding_isometry,Matrix.one_mul]
  have hP:=GramCov.orthogonal_projection_positive P hPs hPi
  have hPcs : (1-P)ᵀ=1-P:=by simp only [Matrix.transpose_sub,Matrix.transpose_one,hPs]
  have hPci : (1-P)*(1-P)=1-P:=by simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hPi];abel
  have hPc:=GramCov.orthogonal_projection_positive (1-P) hPcs hPci
  have hA0 (ω : Ω) : (A0 ω).PosDef:=GramCov.LocalEnergy.rectangular_congruence_positive Γ (s₀ ω).1.2 (hI ω)
    (GramCov.LocalEnergy.source_coordinate_bijective p q m k Ac Bc Smap W hbij).1
  have hAm : Measurable[F 0] A0:=@GramCov.LocalEnergy.fixed_congruence_measurable Ω (F 0) _ _ Γ _ hs₀.fst.snd
  have hrrm (t : ℕ) : Measurable[F 0] (rr t):=@GramCov.LocalEnergy.source_true_reference_initial_measurable Ω (F 0) p q _ truth Γ r hr t
  have hBm (t : ℕ) : Measurable[F 0] (B t):=@GramCov.LocalEnergy.reference_envelope_measurable Ω (F 0) _ A0 P rr H hAm hrrm hHm t
  have hMm (t : ℕ) : Measurable (M t):=(@GramCov.LocalEnergy.fixed_congruence_measurable Ω (F t) _ _ Γ _
    (GramCov.LocalEnergy.source_closed_run_adapted F p q truth s₀ hs₀ r w hr hw t).fst.snd).mono (F.le t) le_rfl
  have hphi (t : ℕ) : Measurable[F t] (phi t):=GramCov.LocalEnergy.source_coordinate_regressor_adapted F p q (m+(k+1)) truth Γ s₀ hs₀ r w hr hw t
  have hstop (t : ℕ) : MeasurableSet {ω|(t:WithTop ℕ)≤τ ω}:=GramCov.matrixmax_physical_stop_test_measurable F τ hτ t
  have hBinit (ω : Ω) : B 0 ω=A0 ω:=by simp only [B,GramCov.LocalEnergy.referenceEnvelope,GramCov.initialReferenceEnvelope,Nat.cast_zero,zero_div,zero_smul,Finset.sum_range_zero,add_zero,Real.log_one]
  apply hscore μ F L H hLm hHm hL hH B hBm
    (fun ω=>original_reference_envelope_monotone (A0 ω) P hP hPc (fun j=>rr j ω) (H ω) (zero_lt_one.trans_le ((hL ω).trans (hH ω))))
    (fun ω=>by
      simpa only [B,GramCov.LocalEnergy.referenceEnvelope,GramCov.initialReferenceEnvelope,Nat.cast_zero,zero_div,zero_smul,Finset.sum_range_zero,add_zero,Real.log_one] using
        GramCov.LocalEnergy.prior_order_from_quadratic (A0 ω) (hA0 ω) (L ω) (hprior ω))
    (fun t ω=>by rw [hBinit];exact original_reference_envelope_upper (A0 ω) P hPc (fun j=>rr j ω) (H ω) Br ((hL ω).trans (hH ω)) hBr (fun j=>hrrbound (fun i=>r i ω) (fun i=>hrb i ω) j) t)
    (fun t ω=>by simpa only [one_mul] using original_reference_envelope_lower (A0 ω) P (hA0 ω) hPs hPi (fun j=>rr j ω) (H ω) (L ω) (hL ω) (hH ω) (hprior ω) t)
    M hMm G hG τ hstop hτ hlower phi hphi w hw K hK
    (fun t ω ht hω=>by
      have hi:=GramCov.LocalEnergy.source_closed_coordinate_information p q m k truth Ac Bc Smap W (s₀ ω) (fun j=>r j ω) (fun j=>w j ω) t
      change M t ω=Paper002.information (A0 ω) (fun j=>phi j ω) t at hi
      have hnonneg : (0:Mat (m+(k+1)))≤A0 ω:=(hA0 ω).posSemidef.nonneg
      have hh:=add_le_add_right hnonneg (∑j∈Finset.range t,vecMulVec (phi j ω) (phi j ω))
      simp only [zero_add] at hh
      change (∑j∈Finset.range t,vecMulVec (phi j ω) (phi j ω))≤Paper002.information (A0 ω) (fun j=>phi j ω) t at hh
      rw [←hi] at hh
      exact hh.trans (hupper t ω ht hω)) hmean hhigh

end GramCov.Nonexit
