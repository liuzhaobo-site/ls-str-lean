import Paper.SourceFirLocalizedBudget
import Paper.PredictableChances
import Paper.FirInformationLimit
import Paper.SourceActualBurstSelection
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option Elab.async false
open Real Matrix Polynomial MeasureTheory ProbabilityTheory Filter Asymptotics Set Paper002 Paper002.Moment
open GramCov.GrowthState GramCov.GlobalActual Paper002.Moment.FirStoppedScore Paper002.Moment.BurstWindow
open scoped ProbabilityTheory ENNReal Topology BigOperators Classical
namespace GramCov.FirCooling
universe u

-- main.tex:350-366. Actual FIR cooling, original bursts, continued-noise localization and Levy convergence give the original full-time rates.
theorem source_fir_global_recovery
    (guo : Paper002.Moment.GuoGlobal.GuoRegularizedLSBounds.{u}) (guoFixed : GuoRegularizedFixedPrior.{u})
    (q : ℕ) (b : Vec (q+1))
    (hB : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) b).map Complex.ofRealHom).eval z≠0)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s_init : Paper002.ClosedState 0 q) (hI : s_init.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hmean : ∀j,μ[w j|fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,positiveConditionalMoment (fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (fullReferenceFiltration r w hr hw j) μ
      (fun x=>ENNReal.ofReal (|w j x|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hdefined : ∀ᵐω∂μ,∀j,Paper002.closedGain 0 q
      (Paper002.closedRun 0 q (Fin.append (fun i : Fin 0=>Fin.elim0 i) b) s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0) :
    let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
    ∀ᵐω∂μ,(Paper002.regressorEnergy (Paper002.closedTrajectory 0 q truth s_init (fun j=>r j ω) (fun j=>w j ω))
      =O[atTop](fun n=>(n:ℝ))) ∧
      (fun n=>∑j∈Finset.range n,(Paper002.closedResidual 0 q truth s_init (fun j=>r j ω) (fun j=>w j ω) j)^2)
        =o[atTop](fun n=>(n:ℝ)) := by
  classical
  dsimp only
  let truth:=Fin.append (fun i : Fin 0=>Fin.elim0 i) b
  have hcoeff : trueInputCoefficients 0 q truth=b:=by
    ext i
    simp only [trueInputCoefficients,truth,Fin.append_right]
  have hBactual : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1) (trueInputCoefficients 0 q truth)).map Complex.ofRealHom).eval z≠0:=by
    simpa only [hcoeff] using hB
  let F:=fullReferenceFiltration r w hr hw
  let run:=fun n ω=>Paper002.closedRun 0 q truth s_init (fun j=>r j ω) (fun j=>w j ω) n
  let E:=closedFailure 0 q truth s_init r w
  obtain ⟨s,hs,hsν,hs3⟩:=admissible_moment_order ν hν
  have htwo : 2/ν<1:=(div_lt_one (by linarith : 0<ν)).mpr hν
  obtain ⟨γ,hγ,hγ1⟩:=exists_between htwo
  obtain ⟨γ₁,hγγ₁,hγ₁⟩:=exists_between hγ1
  let A:=sourceBurstEligible 0 q truth s_init r w γ₁
  let G:=fun n : ℕ=>{ω : Ω | (∑j∈Finset.range (q+1),w (n+j) ω^2)≤4*((q+1:ℕ):ℝ)*σ^2}
  have hbursts:=source_actual_failure_burst_selection guo μ 0 q truth hBactual s_init hI r w hr hw
    σ ν γ₁ hσ hν (hγ.trans hγγ₁) hγ₁ hmean hvar hhigh href hdefined
  have hnoise (n : ℕ):=source_burst_noise_event μ F w
    (fun j=>full_reference_innovation_measurable r w hr hw j) σ hσ hvar n (q+1) (by omega)
  have hchances : ∀ᵐω∂μ,(∃ᶠn in atTop,ω∈A n)→∃ᶠn in atTop,ω∈A n∩G n:=by
    apply frequent_predictable_chances μ F A G
      (fun n=>source_burst_eligible_measurable 0 q truth s_init r w hr hw γ₁ n)
      (fun n=>(le_iSup F (n+(q+1))) _ (hnoise n).1) (3/4) (by norm_num)
    intro n
    filter_upwards [(hnoise n).2] with ω hp hA
    exact hp
  let Dl:=jointLocalization μ F r w s
  have hDl (i : ℕ×ℕ) : MeasurableSet[⨆n,F n] (Dl i):=joint_localization_measurable μ r w hr hw s i
  have hcover:=joint_localization_cover μ r w hr hw s ν (by linarith) hsν.le href hhigh
  have hratio:=source_original_fir_burst_limit guo q truth hBactual μ F (fun _=>s_init) measurable_const r w
    (fun j=>full_reference_measurable r w hr hw j 0) (fun j=>full_reference_innovation_measurable r w hr hw j)
    (fun _=>hI) σ ν γ γ₁ hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined
  have hz : μ E=0:=by
    apply GramCov.localized_recovery_null μ F E Dl
      (closed_failure_measurable 0 q truth s_init r w hr hw) hDl hcover 0 (by norm_num)
    intro i
    obtain ⟨δ,CB,C,Lstar,hδ,hCB,hC,hLstar,hlocal⟩:=
      source_fir_localized_failure_budget.{u} guoFixed b hB (Classical.choice (fir_filters b hB)) i.1 i.2 s σ hs hs3 hσ
    have hbud:=source_original_fir_cooling_budget_limit guo q truth hBactual μ F (fun _=>s_init) measurable_const r w
      (fun j=>full_reference_measurable r w hr hw j 0) (fun j=>full_reference_innovation_measurable r w hr hw j)
      (fun _=>hI) σ ν γ γ₁ hσ hν hγ hγγ₁ hγ₁ hmean hvar hhigh href hdefined CB (σ^2) δ C s hCB.le (sq_nonneg _) hδ hs
    have hloc : ∀ᵐω∂μ,∀n,Lstar≤
        smallestEigenvalue (show 0<0+(q+1) by omega) (run (n+(q+1)) ω).1.2
          (Paper002.closed_information_positive 0 q truth s_init hI (fun j=>r j ω) (fun j=>w j ω) (n+(q+1))).isHermitian→
        μ[(E∩Dl i).indicator (fun _=>(1:ℝ))|F (n+(q+1))] ω≤
          32*(Paper002.energy (run (n+(q+1)) ω).1.2 ((run (n+(q+1)) ω).1.1-truth)+
            σ^2*((q+1+⌈CB*Real.log (Real.exp 1+‖WithLp.toLp 2 (physicalHistory 0 q (run (n+(q+1)) ω))‖^2)⌉₊:ℕ):ℝ))/
          (δ^2*smallestEigenvalue (show 0<0+(q+1) by omega) (run (n+(q+1)) ω).1.2
          (Paper002.closed_information_positive 0 q truth s_init hI (fun j=>r j ω) (fun j=>w j ω) (n+(q+1))).isHermitian)+
          C*(smallestEigenvalue (show 0<0+(q+1) by omega) (run (n+(q+1)) ω).1.2
          (Paper002.closed_information_positive 0 q truth s_init hI (fun j=>r j ω) (fun j=>w j ω) (n+(q+1))).isHermitian)^(-(s-2)/4):=by
      apply ae_all_iff.mpr
      intro n
      simpa only [E,Dl,F,run,truth] using hlocal μ r w hr hw s_init hI hmean hvar (n+(q+1))
    filter_upwards [hbursts,hchances,hratio,hbud,hloc] with ω hburst hchance hrat hbudget hloc
    intro hf
    obtain ⟨times,ht,hAt⟩:=hburst hf.1
    have hfA : ∃ᶠn in atTop,ω∈A n:=by
      by_contra hn
      have he:=ht.eventually (Filter.not_frequently.mp hn)
      obtain ⟨k,hk⟩:=he.exists
      exact hk (hAt k)
    obtain ⟨tt,htt,hAG⟩:=Filter.subseq_forall_of_frequently (x:=fun n : ℕ=>n)
      (p:=fun n=>ω∈A n∩G n) tendsto_id (hchance hfA)
    let L:=fun n=>smallestEigenvalue (show 0<0+(q+1) by omega) (run (n+(q+1)) ω).1.2
      (Paper002.closed_information_positive 0 q truth s_init hI (fun j=>r j ω) (fun j=>w j ω) (n+(q+1))).isHermitian
    let V:=fun n=>Paper002.energy (run (n+(q+1)) ω).1.2 ((run (n+(q+1)) ω).1.1-truth)
    let M:=fun n=>‖WithLp.toLp 2 (physicalHistory 0 q (run (n+(q+1)) ω))‖
    let l:=atTop ⊓ Filter.principal {n : ℕ|ω∈A n∩G n}
    have htl : Tendsto tt atTop l:=tendsto_inf.mpr ⟨htt,tendsto_principal.mpr (Eventually.of_forall hAG)⟩
    have hLp (n : ℕ) : 0<L n:=smallest_eigenvalue_positive _ _ _
      (Paper002.closed_information_positive 0 q truth s_init hI (fun j=>r j ω) (fun j=>w j ω) (n+(q+1)))
    have hVp (n : ℕ) : 0≤V n:=by
      simpa only [V,Paper002.energy,star_trivial] using
        (Paper002.closed_information_positive 0 q truth s_init hI (fun j=>r j ω) (fun j=>w j ω) (n+(q+1))).posSemidef.2
          ((run (n+(q+1)) ω).1.1-truth)
    have hratio' : Tendsto (fun n=>(V n+Real.log (Real.exp 1+(M n)^2))/L n) l (𝓝 0):=by
      have hnorm (st : Paper002.ClosedState 0 q) : ‖WithLp.toLp 2 (physicalHistory 0 q st)‖^2=GuoBursts.physicalHistorySquare 0 q st:=
        GramCov.FrozenTracking.physical_history_closed_norm 0 q st
      simpa only [l,A,G,sourceBurstEligible,Set.mem_inter_iff,Set.mem_setOf_eq,and_assoc,L,V,M,run,
        Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one,hnorm,Nat.zero_add] using hrat
    have hLlarge : ∀ᶠk in atTop,Lstar≤L (tt k):=
      ((information_infty_of_combined_ratio l L V M hLp hVp hratio').comp htl).eventually (eventually_ge_atTop Lstar)
    let B:=fun n=>32*(V n+σ^2*((q+1+⌈CB*Real.log (Real.exp 1+(M n)^2)⌉₊:ℕ):ℝ))/(δ^2*L n)+C*(L n)^(-(s-2)/4)
    have hBzero : Tendsto B l (𝓝 0):=by
      simpa only [B,l,A,G,sourceBurstEligible,Set.mem_inter_iff,Set.mem_setOf_eq,and_assoc,L,V,M,run] using hbudget
    have hshift : Tendsto (fun k=>tt k+(q+1)) atTop atTop:=(tendsto_add_atTop_nat (q+1)).comp htt
    refine ⟨fun k=>tt k+(q+1),hshift,fun k=>B (tt k),hBzero.comp htl,?_⟩
    filter_upwards [hLlarge] with k hk
    simpa only [zero_add,B,V,L,M] using hloc (tt k) hk
  have hnot : ∀ᵐω∂μ,ω∉E:=by simpa only [ae_iff,not_not] using hz
  filter_upwards [hnot] with ω hω
  simpa only [E,closedFailure,Set.mem_setOf_eq,not_not] using hω
end GramCov.FirCooling
