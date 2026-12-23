import TAC.RestartNext
import TAC.LeverageFinal
import LegacyPaper002.ConditionalUnion
namespace TAC
open MeasureTheory Paper002 Filter
open scoped ProbabilityTheory Topology
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (F : Filtration ℕ mΩ) (n : ℕ)
-- main.tex 196–206, 261–272. Entry need not be measurable at n after intersecting
-- with the future level. Compare with a measurable envelope of lower bounds.
theorem decreasing_safe (E : ℕ → Set Ω) (hm : ∀ j, MeasurableSet (E j))
    (hd : Antitone E) (I : Set Ω)
    (hp : ∀ j, ∀ᵐ ω ∂μ, ω ∈ I →
      1/2 ≤ μ[(E j).indicator (fun _ => (1:ℝ)) | F n] ω) :
    ∀ᵐ ω ∂μ, ω ∈ I →
      1/2 ≤ μ[(⋂ j, E j).indicator (fun _ => (1:ℝ)) | F n] ω := by
  let X := fun j => (E j).indicator (fun _ => (1:ℝ))
  let Y := (⋂ j, E j).indicator (fun _ => (1:ℝ))
  let U := {ω | ∀ j, 1/2 ≤ μ[X j | F n] ω}
  have hu : MeasurableSet[F n] U := by
    unfold U
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le measurable_const
      (stronglyMeasurable_condExp.measurable)
  have hi (j) : Integrable (X j) μ := (integrable_const _).indicator (hm j)
  have hy : Integrable Y μ := (integrable_const _).indicator (MeasurableSet.iInter hm)
  let B := U.indicator (fun _ => (1/2:ℝ))
  have hb : Integrable B μ := (integrable_const _).indicator (F.le n _ hu)
  have hle : B ≤ᵐ[μ] μ[Y | F n] := by
    apply ae_le_from_subsigma_integrals (F n) μ (F.le n) _ _ hb integrable_condExp
      (stronglyMeasurable_const.indicator hu) stronglyMeasurable_condExp
    intro A hA
    rw [setIntegral_condExp (F.le n) hy hA]
    have hlim (ω : Ω) : Tendsto (fun j => X j ω) atTop (𝓝 (Y ω)) := by
      by_cases h : ω ∈ ⋂ j, E j
      · exact tendsto_const_nhds.congr fun j => by simp [X,Y,h,Set.mem_iInter.mp h j]
      · obtain ⟨j,hj⟩ := not_forall.mp (mt Set.mem_iInter.mpr h)
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop j] with k hk
        have h' : ω ∉ E k := fun hx => hj (hd hk hx)
        simp [X,Y,h,h']
    have ht := tendsto_integral_of_dominated_convergence (μ := μ.restrict A)
      (fun _ => (1:ℝ)) (fun j => (hi j).aestronglyMeasurable.restrict)
      (integrable_const _) (fun j => Eventually.of_forall fun ω => by
        by_cases h : ω ∈ E j <;> simp [X,h]) (Eventually.of_forall hlim)
    refine ge_of_tendsto ht (Eventually.of_forall fun j => ?_)
    rw [← setIntegral_condExp (F.le n) (hi j) hA]
    apply setIntegral_mono_ae hb.integrableOn integrable_condExp.integrableOn
    have hpos : 0 ≤ᵐ[μ] μ[X j | F n] := condExp_nonneg
      (Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    filter_upwards [hpos] with ω hh
    by_cases hw : ω ∈ U
    · rw [show B ω = 1/2 from Set.indicator_of_mem hw _]
      exact hw j
    · simpa [B,hw] using hh
  filter_upwards [hle,ae_all_iff.mpr hp] with ω h h' using fun hx => by
    have hw : ω ∈ U := fun j => h' j hx
    simpa only [B,Set.indicator_of_mem hw] using h

-- main.tex 196–206. Different horizons may use unrelated auxiliary events.
theorem safe_from_windows (G I : Set Ω) (hG : MeasurableSet G)
    (h : Ω → ℕ → ℝ) (hh : ∀ j, Measurable (fun ω => h ω j))
    (K : ℝ) (hw : ∀ N : ℕ, ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, ω ∈ E → ω ∈ G → ∀ j < N, h ω (n+j) ≤ K) ∧
      (∀ᵐ ω ∂μ, ω ∈ I → 1/2 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F n] ω)) :
    ∃ S : Set Ω, MeasurableSet S ∧
      (∀ᵐ ω ∂μ, ω ∈ S → ω ∈ G → ∃ H, ∀ᶠ i in atTop, h ω i ≤ H) ∧
      (∀ᵐ ω ∂μ, ω ∈ I → 1/2 ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] ω) := by
  let E := fun N : ℕ => Gᶜ ∪ {ω | ∀ j < N, h ω (n+j) ≤ K}
  have he (N) : MeasurableSet (E N) := by
    apply hG.compl.union
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (hh _) measurable_const
  have hd : Antitone E := fun _ _ hab _ hx => hx.imp_right fun hu j hj => hu j (hj.trans_le hab)
  refine ⟨⋂ j, E j,MeasurableSet.iInter he,?_,decreasing_safe μ F n E he hd I ?_⟩
  · filter_upwards with ω
    intro hs hg
    refine ⟨K,?_⟩
    filter_upwards [eventually_ge_atTop n] with i hi
    have h' := (Set.mem_iInter.mp hs (i-n+1)).resolve_left (fun h0 => h0 hg)
    simpa [Nat.add_sub_of_le hi] using h' (i-n) (Nat.lt_succ_self _)
  · intro N
    obtain ⟨A,ha,hs,hp⟩ := hw N
    have hb := condExp_mono (m := F n) ((integrable_const (μ := μ) (1:ℝ)).indicator ha)
      ((integrable_const (1:ℝ)).indicator (he N)) (by
        filter_upwards [hs] with ω hω
        by_cases hw' : ω ∈ A
        · have hx : ω ∈ E N := or_iff_not_imp_left.mpr fun hg => hω hw' (not_not.mp hg)
          rw [Set.indicator_of_mem hw',Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hw']
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    filter_upwards [hb,hp] with ω h1 h2 using fun h3 => (h2 h3).trans h1

universe u
set_option maxHeartbeats 4000000
-- main.tex 137–143, 196–206. Apply continuity from above to the actual trajectory.
theorem performance_from_windows (estimates :
    ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (truth : Vec (p+(q+1)))
    (hPlantMin : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s_init : Paper002.ClosedState p q) (hI : s_init.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hmean : ∀j,μ[w j|Paper002.fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (|w j ω|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hdefined : ∀ᵐω∂μ,∀j,Paper002.closedGain p q
      (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0),
    let run := fun n ω => closedRun p q truth s_init (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory p q truth s_init (fun j => r j ω) (fun j => w j ω)
    let F := fullReferenceFiltration r w hr hw
    let V := fun ω n => energy (run n ω).1.2 ((run n ω).1.1-truth)
    let h := fun ω n => leverage (run n ω).1.2 (v ω n)
    let M := fun ω => information s_init.1.2 (v ω)
    let L := fun ω n => Paper002.Moment.BurstWindow.smallestEigenvalue (by omega)
      (M ω n) (information_positive_all _ (v ω) hI n).isHermitian
    let D := fun ω n => Real.log (1+‖GramCov.euclideanOperator (M ω n)‖ / L ω n)

    let G := levels μ r w hr hw ν
    (∀ k, ∃ c : ℝ, 0 < c ∧ ∀ n, ∃ K : ℝ, ∀ N : ℕ, ∃ S : Set Ω, MeasurableSet S ∧
      (∀ᵐ ω ∂μ, ω ∈ S → ω ∈ G k → ∀ j < N, h ω (n+j) ≤ K) ∧
      (∀ᵐ ω ∂μ, ω ∈ G k →
        1+V ω n+coordinateSquare (v ω n)+D ω n ≤ c*L ω n →
        1/2 ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] ω))) : Performance.{u} := by
  apply performance_from_entry
  intro Ω' m' μ' inst p q θ hB s hI r w hr hw σ ν hσ hν hm hv hh href hd
  have he := estimates μ' p q θ hB s hI r w hr hw σ ν hσ hν hm hv hh href hd
  intro run v F' V h M L D G k
  obtain ⟨c,hc,hc'⟩ := he k
  refine ⟨c,hc,?_⟩
  intro n'
  obtain ⟨K,hK⟩ := hc' n'
  have hg : MeasurableSet (G k) := (show (⨆ i, F' i) ≤ m' from iSup_le F'.le) _
    (levels_measurable μ' r w hr hw ν k)
  have hmeas (i) : Measurable (fun ω => h ω i) := by
    have hp := (closed_phi_adapted p q θ s r w hr hw i).mono (F'.le i) le_rfl
    have hs := (closed_run_adapted p q θ s r w hr hw i).mono (F'.le i) le_rfl
    exact measurable_dot_product _ _ _ hp (measurable_matrix_mulVec _ _ _
      ((measurable_matrix_inverse _).comp hs.fst.snd) hp)
  let I := {ω | ω ∈ G k ∧ 1+V ω n'+coordinateSquare (v ω n')+D ω n' ≤ c*L ω n'}
  have hu := safe_from_windows μ' F' n' (G k) I hg h hmeas K (by
    intro N
    obtain ⟨E,hE,hb,hp⟩ := hK N
    exact ⟨E,hE,hb,hp.mono fun _ h0 hx => h0 hx.1 hx.2⟩)
  obtain ⟨S,hS,hs,hp⟩ := hu
  exact ⟨S,hS,hs,hp.mono fun _ h0 hx hy => h0 ⟨hx,hy⟩⟩

-- main.tex 196–206. Horizon-independent cap within each restart stratum.
theorem performance_from_finite_strata (estimates :
    ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : ℕ) (truth : Vec (p+(q+1)))
    (hPlantMin : ∀z : ℂ,‖z‖≤1→((Polynomial.ofFn (q+1)
      (GramCov.GrowthState.trueInputCoefficients p q truth)).map Complex.ofRealHom).eval z≠0)
    (s_init : Paper002.ClosedState p q) (hI : s_init.1.2.PosDef)
    (r w : ℕ→Ω→ℝ) (hr : ∀j,Measurable (r j)) (hw : ∀j,Measurable (w j))
    (σ ν : ℝ) (hσ : 0<σ^2) (hν : 2<ν)
    (hmean : ∀j,μ[w j|Paper002.fullReferenceFiltration r w hr hw j]=ᵐ[μ]fun _=>0)
    (hvar : ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (w j ω^2))=ᵐ[μ]fun _=>ENNReal.ofReal (σ^2))
    (hhigh : ∀ᵐω∂μ,∃K : ℝ,0≤K ∧ ∀j,positiveConditionalMoment (Paper002.fullReferenceFiltration r w hr hw j) μ
      (fun ω=>ENNReal.ofReal (|w j ω|^ν)) ω≤ENNReal.ofReal K)
    (href : ∀ᵐω∂μ,∃Y : ℝ,∀j,|r j ω|≤Y)
    (hdefined : ∀ᵐω∂μ,∀j,Paper002.closedGain p q
      (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0),
    let run := fun n ω => closedRun p q truth s_init (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory p q truth s_init (fun j => r j ω) (fun j => w j ω)
    let F := fullReferenceFiltration r w hr hw
    let V := fun ω n => energy (run n ω).1.2 ((run n ω).1.1-truth)
    let h := fun ω n => leverage (run n ω).1.2 (v ω n)
    let M := fun ω => information s_init.1.2 (v ω)
    let L := fun ω n => Paper002.Moment.BurstWindow.smallestEigenvalue (by omega)
      (M ω n) (information_positive_all _ (v ω) hI n).isHermitian
    let D := fun ω n => Real.log (1+‖GramCov.euclideanOperator (M ω n)‖ / L ω n)

    let G := levels μ r w hr hw ν
    (∀ k, ∃ c : ℝ, 0 < c ∧ ∀ n, ∀ j : ℕ, ∃ K : ℝ, ∀ N : ℕ, ∃ S : Set Ω, MeasurableSet S ∧
      (∀ᵐ ω ∂μ, ω ∈ S → (j:ℝ) ≤ L ω n → L ω n < (j:ℝ)+1 → ω ∈ G k → ∀ t < N, h ω (n+t) ≤ K) ∧
      (∀ᵐ ω ∂μ, ω ∈ G k →
        1+V ω n+coordinateSquare (v ω n)+D ω n ≤ c*L ω n →
        (j:ℝ) ≤ L ω n → L ω n < (j:ℝ)+1 → 1/2 ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] ω))) : Performance.{u} := by
  apply performance_from_strata
  intro Ω m μ inst p q θ hB s hI r w hr hw σ ν hσ hν hm hv hh href hd run v F V h M L D G k
  obtain ⟨c,hc,he⟩ := estimates μ p q θ hB s hI r w hr hw σ ν hσ hν hm hv hh href hd k
  refine ⟨c,hc,fun n j => ?_⟩
  obtain ⟨K,hK⟩ := he n j
  have hg : MeasurableSet (G k) := (show (⨆ i, F i) ≤ m from iSup_le F.le) _
    (levels_measurable μ r w hr hw ν k)
  have hM : Measurable[F n] (fun ω => M ω n) := by
    simp only [M,v,← closed_information]
    exact (closed_run_adapted p q θ s r w hr hw n).fst.snd
  have hL : Measurable (fun ω => L ω n) :=
    (GramCov.FirCooling.smallest_eigenvalue_measurable (mΩ := F n) (by omega) _ hM
      (fun ω => (information_positive_all _ (v ω) hI n).isHermitian)).mono (F.le n) le_rfl
  have hmeas (i) : Measurable (fun ω => h ω i) := by
    have hp := (closed_phi_adapted p q θ s r w hr hw i).mono (F.le i) le_rfl
    have hs := (closed_run_adapted p q θ s r w hr hw i).mono (F.le i) le_rfl
    exact measurable_dot_product _ _ _ hp (measurable_matrix_mulVec _ _ _
      ((measurable_matrix_inverse _).comp hs.fst.snd) hp)
  let U := G k ∩ {ω | (j:ℝ) ≤ L ω n ∧ L ω n < (j:ℝ)+1}
  have hU : MeasurableSet U := hg.inter ((measurableSet_le measurable_const hL).inter
    (measurableSet_lt hL measurable_const))
  let I := {ω | ω ∈ U ∧ 1+V ω n+coordinateSquare (v ω n)+D ω n ≤ c*L ω n}
  have hu := safe_from_windows μ F n U I hU h hmeas K (by
    intro N
    obtain ⟨E,hE,hb,hp⟩ := hK N
    exact ⟨E,hE,hb.mono fun _ h0 hx hy => h0 hx hy.2.1 hy.2.2 hy.1,
      hp.mono fun _ h0 hx => h0 hx.1.1 hx.2 hx.1.2.1 hx.1.2.2⟩)
  obtain ⟨S,hS,hs,hp⟩ := hu
  exact ⟨S,hS,hs.mono fun _ h0 hx hl hr hg => h0 hx ⟨hg,hl,hr⟩,
    hp.mono fun _ h0 hg he hl hr => h0 ⟨⟨hg,hl,hr⟩,he⟩⟩
end TAC
