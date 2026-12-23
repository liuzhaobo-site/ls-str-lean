import Paper.SourceFirGlobalRecovery
import Paper.SourceGuoFixedPriorAdapter
import TAC.Restart8
namespace TAC
open Real MeasureTheory Filter Paper002 Paper002.Moment Paper002.Moment.FirStoppedScore
open GramCov.GrowthState GramCov.GlobalActual GramCov.FirCooling
open scoped ProbabilityTheory ENNReal Topology
set_option maxHeartbeats 4000000
universe u

-- main.tex 196–206, 619–661. Alternative FIR proof via cooling.
theorem cooling_threshold (q : ℕ) (CB κ δ C s R : ℝ)
    (hb : 0 < CB) (hk : 0 ≤ κ) (hd : 0 < δ) (hs : 2 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V M L : ℝ), 0 ≤ V → 0 < L → 1+V+M^2 ≤ c*L →
      R ≤ L ∧ 32*(V+κ*((q+⌈CB*log (exp 1+M^2)⌉₊:ℕ):ℝ))/(δ^2*L)+C*L^(-(s-2)/4) ≤ 1/2 := by
  by_contra! h
  choose V M L hv hl he hx using fun i : ℝ => h (exp (-i)) (exp_pos _)
  have ht : Tendsto (fun i => (V i+log (exp 1+(M i)^2))/L i) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (show Tendsto (fun i : ℝ => (exp 1+1)*exp (-i)) atTop (𝓝 0) by
      simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul (exp 1+1))
    · filter_upwards with i
      exact div_nonneg (add_nonneg (hv i) (log_nonneg (by
        linarith [one_le_exp (by norm_num : (0:ℝ) ≤ 1),sq_nonneg (M i)]))) (hl i).le
    · filter_upwards with i
      rw [div_le_iff₀ (hl i)]
      have hi : 1 ≤ exp (-i)*L i := by linarith [he i,hv i,sq_nonneg (M i)]
      linarith only [log_le_sub_one_of_pos (by positivity : 0 < exp 1+(M i)^2),
        mul_le_mul_of_nonneg_left hi (exp_pos 1).le,he i]
  have hu := fir_cooling_failure_of_combined_ratio atTop q CB κ δ C s hb.le hk hd hs L V M hl hv ht
  obtain ⟨i,hi,hi'⟩ := ((information_infty_of_combined_ratio atTop L V M hl hv ht).eventually
    (eventually_ge_atTop R) |>.and (hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))).exists
  exact (hx i hi).not_ge hi'.le

-- main.tex 196–206. A finite pathwise bound is measurable.
theorem tail_set {Ω : Type*} [MeasurableSpace Ω] (h : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (h j)) :
    MeasurableSet {ω | ∃ K : ℝ, ∀ j, h j ω ≤ K} := by
  rw [show {ω | ∃ K : ℝ, ∀ j, h j ω ≤ K} = ⋃ k : ℕ, ⋂ j, {ω | h j ω ≤ (k:ℝ)} by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_iInter]
    constructor
    · rintro ⟨K,hK⟩
      obtain ⟨k,hk⟩ := exists_nat_ge K
      exact ⟨k,fun j => (hK j).trans hk⟩
    · rintro ⟨k,hk⟩
      exact ⟨k,hk⟩]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun j => measurableSet_le (hm j) measurable_const

-- main.tex 196–206, 619–661. Adapt SourceFirLocalizedBudget to the stronger leverage event.
theorem fir_tail_budget (guo : GuoRegularizedFixedPrior.{u}) {q : ℕ} (b : Vec (q+1))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0)
    (D : FirFilterData b hB) (a bcap : ℕ) (s σ : ℝ) (hs : 2<s) (hs3 : s<3) (hσ : 0<σ^2) :
    ∃δ CB C Lstar : ℝ,0<δ ∧ 0<CB ∧ 0≤C ∧ 1≤Lstar ∧
      ∀{Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
      (s_init : ClosedState 0 q) (hI : s_init.1.2.PosDef)
      (hmean : ∀j,μ[w j|fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
      (hvar : ∀j,positiveConditionalMoment (fullReferenceFiltration r w hr hw j) μ
        (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2)) (N : ℕ),
      let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
      let run:=fun n ω=>Paper002.closedRun 0 q truth s_init (fun j=>r j ω) (fun j=>w j ω) n
      let L:=fun ω=>Paper002.Moment.BurstWindow.smallestEigenvalue (show 0<0+(q+1) by omega)
        (run N ω).1.2 (Paper002.closed_information_positive 0 q truth s_init hI (fun j=>r j ω) (fun j=>w j ω) N).isHermitian
      let V:=fun ω=>energy (run N ω).1.2 ((run N ω).1.1-truth)
      let T:=fun ω=>q+1+⌈CB*Real.log (Real.exp 1+‖WithLp.toLp 2 (physicalHistory 0 q (run N ω))‖^2)⌉₊
      ∀ᵐω∂μ,Lstar≤L ω→
        μ[({ω | ¬ ∃ K : ℝ, ∀ j, leverage (run (N+j) ω).1.2
          (closedTrajectory 0 q truth s_init (fun l => r l ω) (fun l => w l ω) (N+j)) ≤ K} ∩ jointLocalization μ (fullReferenceFiltration r w hr hw) r w s (a,bcap)).indicator
          (fun _=>(1:ℝ))|fullReferenceFiltration r w hr hw N] ω≤
          32*(V ω+σ^2*(T ω:ℝ))/(δ^2*L ω)+C*(L ω)^(-(s-2)/4) := by
  let K:=max (bcap:ℝ) (|σ|^s)
  have hK : 0≤K:=(Nat.cast_nonneg (α:=ℝ) bcap).trans (le_max_left _ _)
  obtain ⟨δ,δbig,CB,MY,C,Lstar,hδ,hδbig,hδD,hδlt,hCB,hMY,hC,hLstar,hApply⟩:=
    source_fir_global_cooling_and_accepted_rates.{u} guo b hB D (a:ℝ) s K (Nat.cast_nonneg a) hs hs3 hK
  refine ⟨δ,CB,C,Lstar,hδ,hCB,hC,hLstar,?_⟩
  intro Ω mΩ μ inst r w hr hw s_init hI hmean hvar N
  dsimp only
  let F:=fullReferenceFiltration r w hr hw
  let H:=productFiltration F signFiltration
  let Hf:=GramCov.shiftedFiltration H N
  let ρ:=μ.prod (signPathMeasure σ)
  letI : IsProbabilityMeasure (signPathMeasure σ):=sign_path_probability σ
  let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
  let run:=fun n ω=>Paper002.closedRun 0 q truth s_init (fun j=>r j ω) (fun j=>w j ω) n
  have hrun (n : ℕ) : Measurable[F n] (run n):=Paper002.closed_run_adapted 0 q truth s_init r w hr hw n
  have hIP (ω : Ω) : (run N ω).1.2.PosDef:=Paper002.closed_information_positive 0 q truth s_init hI (fun j=>r j ω) (fun j=>w j ω) N
  let L:=fun ω=>Paper002.Moment.BurstWindow.smallestEigenvalue (show 0<0+(q+1) by omega) (run N ω).1.2 (hIP ω).isHermitian
  have hLm : Measurable[F N] L:=@smallest_eigenvalue_measurable Ω (F N) _ (by omega) _ (hrun N).fst.snd (fun ω=>(hIP ω).isHermitian)
  let Entry : Set Ω:={ω|Lstar≤L ω}
  have hEntry : MeasurableSet[F N] Entry:=measurableSet_le measurable_const hLm
  let sn:=fun z : Ω×(ℕ→ℝ)=>run N z.1
  let rr:=fun j (z : Ω×(ℕ→ℝ))=>boundedReference (a:ℝ) (r (N+j)) z.1
  let ww:=fun j=>continuedNoise μ F w s N (ENNReal.ofReal (bcap:ℝ)) (N+j)
  have hdata:=source_continued_noise_data_from_original_variance μ F w
    (fun j=>full_reference_innovation_measurable r w hr hw j) σ s hσ hmean hvar N bcap
  have hsn : Measurable[Hf 0] sn:=by
    simpa only [Hf,GramCov.shiftedFiltration,Nat.add_zero,H,sn,productFiltration] using (hrun N).comp measurable_fst
  have hrr (j : ℕ) : Measurable[Hf 0] (rr j):=by
    have hrj:=@bounded_reference_measurable Ω (F N) (a:ℝ) (r (N+j)) (full_reference_measurable r w hr hw (N+j) N)
    simpa only [Hf,GramCov.shiftedFiltration,Nat.add_zero,H,rr,productFiltration] using hrj.comp measurable_fst
  have hww (j : ℕ) : Measurable[Hf (j+1)] (ww j):=by
    simpa only [Hf,GramCov.shiftedFiltration,ww,Nat.add_assoc] using hdata.1 (N+j)
  have hmm (j : ℕ) : ρ[ww j|Hf j]=ᵐ[ρ]fun _=>0:=by
    simpa only [ρ,Hf,GramCov.shiftedFiltration,ww] using hdata.2.1 (N+j)
  have hvv (j : ℕ) : ρ[(fun z=>ww j z^2)|Hf j]=ᵐ[ρ]fun _=>σ^2:=by
    simpa only [ρ,Hf,GramCov.shiftedFiltration,ww] using hdata.2.2.1 (N+j)
  have hhh (j : ℕ) : positiveConditionalMoment (Hf j) ρ (fun z=>ENNReal.ofReal (|ww j z|^s))≤ᵐ[ρ]fun _=>ENNReal.ofReal K:=by
    simpa only [ρ,Hf,GramCov.shiftedFiltration,ww,K] using hdata.2.2.2.1 (N+j) (Nat.le_add_right N j)
  have hLp : Measurable[Hf 0] (fun z : Ω×(ℕ→ℝ)=>L z.1):=by
    simpa only [Hf,GramCov.shiftedFiltration,Nat.add_zero,H,productFiltration] using hLm.comp measurable_fst
  have hEp : MeasurableSet[Hf 0] (Prod.fst ⁻¹' Entry):=by
    simpa only [Hf,GramCov.shiftedFiltration,Nat.add_zero,H,productFiltration] using hEntry.preimage measurable_fst
  have hApp:=hApply ρ Hf sn hsn (fun z=>hIP z.1) rr ww hrr hww
    (fun j z=>bounded_reference_bound (a:ℝ) (Nat.cast_nonneg a) (r (N+j)) z.1)
    (σ^2) hσ hmm hvv hhh 0 (fun z=>L z.1) (by simpa using hLp) (Prod.fst ⁻¹' Entry)
    (by simpa using hEp) (fun z hz=>hz)
    (by
      intro z hz x
      simpa only [show ∀(st : Paper002.ClosedState 0 q) (rf wf : ℕ→ℝ),Paper002.closedRun 0 q truth st rf wf 0=st from fun _ _ _=>rfl,sn] using smallest_eigenvalue_quadratic_bound (by omega) (run N z.1).1.2 (hIP z.1).isHermitian x)
  dsimp only at hApp
  let U := {ω | ∃ K : ℝ, ∀ j, leverage (run (N+j) ω).1.2
    (closedTrajectory 0 q truth s_init (fun l => r l ω) (fun l => w l ω) (N+j)) ≤ K}
  let E:=Uᶜ ∩ jointLocalization μ F r w s (a,bcap)
  have hU : MeasurableSet U := by
    apply tail_set
    intro j
    have hp := (closed_phi_adapted 0 q truth s_init r w hr hw (N+j)).mono (F.le _) le_rfl
    have hj := (hrun (N+j)).mono (F.le _) le_rfl
    exact measurable_dot_product _ _ _ hp (measurable_matrix_mulVec _ _ _
      ((measurable_matrix_inverse _).comp hj.fst.snd) hp)
  have hE : MeasurableSet E:=hU.compl.inter ((iSup_le F.le) _
    (joint_localization_measurable μ r w hr hw s (a,bcap)))
  obtain ⟨_,hbad,hbudget,_,hgood⟩ := hApp
  refine conditional_coupled_failure_budget (F N) (signFiltration N) μ (signPathMeasure σ)
    (F.le N) (signFiltration.le N) E _ Entry _ hE hbad ?_ ?_
  · filter_upwards [hgood] with z hz
    intro he
    by_contra hn
    obtain ⟨K,hK⟩ := (hz hn).2.1
    have hweq:=hdata.2.2.2.2 z.1 he.2.2 z.2
    have hreq : (fun j=>rr j z)=(fun j=>r (N+j) z.1):=funext fun j=>bounded_reference_agrees (a:ℝ) (r (N+j)) z.1 (he.2.1 (N+j))
    have hweq' : (fun j=>ww j z)=(fun j=>w (N+j) z.1):=funext fun j=>congrFun hweq (N+j)
    apply he.1
    refine ⟨K,fun j => ?_⟩
    specialize hK j
    rw [hreq,hweq'] at hK
    simpa only [sn,run,truth,closedTrajectory,run_tail,Nat.zero_add] using hK
  · simpa only [Hf,GramCov.shiftedFiltration,H,productFiltration,Nat.add_zero,Nat.zero_add,
      show ∀(st : Paper002.ClosedState 0 q) (rf wf : ℕ→ℝ),Paper002.closedRun 0 q truth st rf wf 0=st from fun _ _ _=>rfl,
      sourceEnergy,run,sn,truth,ρ,Set.mem_preimage] using hbudget

-- main.tex 137–143, 196–206, 261–272. Event for the original FIR process.
theorem fir_entry
    {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℕ) (truth : Vec (0+(q+1)))
    (hPlantMin : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients 0 q truth)).map Complex.ofRealHom).eval z≠0)
    (s_init : Paper002.ClosedState 0 q) (hI : s_init.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hmean : ∀j,μ[w j|Paper002.fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2)) :
    let run := fun n ω => closedRun 0 q truth s_init (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory 0 q truth s_init (fun j => r j ω) (fun j => w j ω)
    let F := fullReferenceFiltration r w hr hw
    let V := fun ω n => energy (run n ω).1.2 ((run n ω).1.1-truth)
    let h := fun ω n => leverage (run n ω).1.2 (v ω n)
    let M := fun ω => information s_init.1.2 (v ω)
    let L := fun ω n => Paper002.Moment.BurstWindow.smallestEigenvalue (by omega)
      (M ω n) (information_positive_all _ (v ω) hI n).isHermitian
    let D := fun ω n => Real.log (1+‖GramCov.euclideanOperator (M ω n)‖ / L ω n)

    let G := levels μ r w hr hw ν
    (∀ k, ∃ c : ℝ, 0 < c ∧ ∀ n, ∃ S : Set Ω, MeasurableSet S ∧
      (∀ᵐ ω ∂μ, ω ∈ S → ω ∈ G k → ∃ K, ∀ᶠ i in atTop, h ω i ≤ K) ∧
      (∀ᵐ ω ∂μ, ω ∈ G k →
        1+V ω n+coordinateSquare (v ω n)+D ω n ≤ c*L ω n →
        1/2 ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] ω)) := by
  intro run v F V h M L D G k
  let b := trueInputCoefficients 0 q truth
  have ht : Fin.append (fun i : Fin 0 => Fin.elim0 i) b = truth := by
    funext i
    refine Fin.addCases (fun j => Fin.elim0 j) (fun j => ?_) i
    simp only [Fin.append_right,b,trueInputCoefficients]
  obtain ⟨s,hs,hsν,hs3⟩ := admissible_moment_order ν hν
  obtain ⟨δ,CB,C,R,hd,hb,_,_,ha⟩ := fir_tail_budget.{u}
    (guo_fixed_prior_of_original GramCov.LiteratureGuo.guo_regularized_bounds) b hPlantMin
    (Classical.choice (fir_filters b hPlantMin)) k (k+1) s σ hs hs3 hσ
  obtain ⟨c,hc,hu⟩ := cooling_threshold (q+1) CB (σ^2) δ C s R hb (sq_nonneg _) hd hs
  refine ⟨c,hc,fun n => ?_⟩
  let U := {ω | ∃ K : ℝ, ∀ j, h ω (n+j) ≤ K}
  let J := jointLocalization μ F r w s (k,k+1)
  let E := Uᶜ ∩ J
  have hU : MeasurableSet U := by
    apply tail_set
    intro j
    have hp := (closed_phi_adapted 0 q truth s_init r w hr hw (n+j)).mono (F.le _) le_rfl
    have hj := (closed_run_adapted 0 q truth s_init r w hr hw (n+j)).mono (F.le _) le_rfl
    exact measurable_dot_product _ _ _ hp (measurable_matrix_mulVec _ _ _
      ((measurable_matrix_inverse _).comp hj.fst.snd) hp)
  have hE : MeasurableSet E := hU.compl.inter ((iSup_le F.le) _
    (joint_localization_measurable μ r w hr hw s (k,k+1)))
  have hJ : ∀ᵐ ω ∂μ, ω ∈ G k → ω ∈ J := by
    filter_upwards [lower_conditional_moment μ r w hr hw s ν (by linarith) hsν.le] with ω hx
    intro hω
    refine ⟨fun j => (hω j).1,fun j => (hx j).trans ?_⟩
    refine (add_le_add_left (hω j).2 _).trans ?_
    simp [ENNReal.ofReal_add,add_comm]
  refine ⟨Eᶜ,hE.compl,?_,?_⟩
  · filter_upwards [hJ] with ω hj
    intro he hg
    have hu' : ω ∈ U := by by_contra hx; exact he ⟨hx,hj hg⟩
    obtain ⟨K,hK⟩ := hu'
    refine ⟨K,?_⟩
    filter_upwards [eventually_ge_atTop n] with i hi
    simpa only [Nat.add_sub_of_le hi] using hK (i-n)
  have hf := ha μ r w hr hw s_init hI hmean hvar n
  simp only [ht] at hf
  have hid : Eᶜ.indicator (fun _ => (1:ℝ)) = (fun _ => (1:ℝ)) - E.indicator (fun _ => (1:ℝ)) := by
    ext ω
    by_cases he : ω ∈ E <;> simp [Set.indicator,he]
  rw [hid]
  filter_upwards [hf,condExp_sub (integrable_const (μ:=μ) (1:ℝ))
    ((integrable_const (1:ℝ)).indicator hE) (F n)] with ω hx hy
  intro _ hi
  have hp := closed_information_positive 0 q truth s_init hI (fun j => r j ω) (fun j => w j ω) n
  have hl : 0 < L ω n := smallest_eigenvalue_positive (by omega) _ _
    (information_positive_all _ (v ω) hI n)
  have hv : 0 ≤ V ω n := by simpa [V,energy,run] using hp.posSemidef.2 ((run n ω).1.1-truth)
  have hD : 0 ≤ D ω n := log_nonneg (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hl.le))
  have hz := hu (V ω n) ‖WithLp.toLp 2 (physicalHistory 0 q (run n ω))‖ (L ω n) hv hl (by
    have hphys : ‖WithLp.toLp 2 (physicalHistory 0 q (run n ω))‖^2 = GuoBursts.physicalHistorySquare 0 q (run n ω) := GramCov.FrozenTracking.physical_history_closed_norm 0 q _
    rw [hphys]
    have hh : coordinateSquare (v ω n) = GuoBursts.physicalHistorySquare 0 q (run n ω) +
        (closedInput 0 q (run n ω) (r n ω))^2 := GuoBursts.closed_regressor_square_decomposition _ _ _ _
    linarith [sq_nonneg (closedInput 0 q (run n ω) (r n ω))])
  have he : μ[E.indicator (fun _ => (1:ℝ)) | F n] ω ≤ 1/2 := by
    simp only [V,run,closed_information] at hx hz
    simpa only [E,U,J,h,F,v,run,closed_information,Set.compl_setOf] using (hx hz.1).trans hz.2
  rw [hy,Pi.sub_apply,condExp_const (F.le n)]
  linarith

-- main.tex 137–143. Full Theorem 1 for p = 0.
theorem fir_performance
  {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℕ) (truth : Vec (0+(q+1)))
    (hPlantMin : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients 0 q truth)).map Complex.ofRealHom).eval z≠0)
    (s_init : Paper002.ClosedState 0 q) (hI : s_init.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hmean : ∀j,μ[w j|Paper002.fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (|w j ω|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hdefined : ∀ᵐω∂μ,∀j,Paper002.closedGain 0 q
      (Paper002.closedRun 0 q truth s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0) :
    ∀ᵐω∂μ,
      ((fun n=>∑j∈Finset.range n,(Paper002.closedResidual 0 q truth s_init (fun j=>r j ω) (fun j=>w j ω) j)^2)
        =o[atTop] logSq) ∧
      (Paper002.regressorEnergy (Paper002.closedTrajectory 0 q truth s_init (fun j=>r j ω) (fun j=>w j ω))
        =O[atTop] (fun n=>(n:ℝ))) ∧
      (let e:=fun n=>(∑j∈Finset.range n,
        (((Paper002.closedRun 0 q truth s_init (fun j=>r j ω) (fun j=>w j ω) j).2.1 0)^2+
          (Paper002.closedInput 0 q (Paper002.closedRun 0 q truth s_init (fun j=>r j ω) (fun j=>w j ω) j) (r j ω))^2))/(n:ℝ)
       ∃K : ℝ,0<K ∧ IsBoundedUnder (·≤·) atTop e ∧ limsup e atTop≤K) ∧
      Tendsto (fun n=>(∑j∈Finset.range n,
        ((Paper002.closedRun 0 q truth s_init (fun j=>r j ω) (fun j=>w j ω) (j+1)).2.1 0-r j ω)^2)/(n:ℝ))
        atTop (𝓝 (σ^2)) := by
  have h := rate_from_two_estimates μ 0 q truth hPlantMin s_init hI r w hr hw σ ν hσ hν
    hmean hvar hhigh href hdefined
    (fir_entry μ q truth hPlantMin s_init hI r w hr hw σ ν hσ hν hmean hvar)
    (leverage_final μ 0 q truth hPlantMin s_init hI r w hr hw σ ν hσ hν hmean hvar hhigh)
  have hW := GenuineNoise.genuine_noise_square_strong_law μ _ w
    (full_reference_innovation_measurable r w hr hw) σ ν hσ hν hvar hhigh
  have hp := GramCov.source_performance_reduction μ 0 q truth hPlantMin (fun _ => s_init) r w (σ^2)
    href (h.mono fun _ he => he.trans logSq_sublinear) hW
  filter_upwards [h,hp] with ω h1 h2 using ⟨h1,h2⟩
end TAC
