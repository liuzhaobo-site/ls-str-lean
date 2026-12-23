import TAC.Levels
import TAC.Nonexit
import TAC.Spectrum
import TAC.Entry
import TAC.Model
namespace TAC
open MeasureTheory Filter Asymptotics Paper002
open scoped ProbabilityTheory
set_option maxHeartbeats 4000000
universe u

-- main.tex 261–282. Localize on a countable cover.
theorem localized_rate {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m)
    (R r V W L H f D : Ω → ℕ → ℝ)
    (hmeas : MeasurableSet[⨆ n, F n] {ω | R ω =o[atTop] logSq})
    (G : ℕ → Set Ω) (hG : ∀ k, MeasurableSet[⨆ n, F n] (G k))
    (hcov : ∀ᵐ ω ∂μ, ∃ k, ω ∈ G k)
    (hloc : ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ n, ∀ᵐ ω ∂μ, ω ∈ G k →
      1+V ω n+f ω n+D ω n ≤ c*L ω n →
      1/2 ≤ μ[({x | R x =o[atTop] logSq} ∪ (G k)ᶜ).indicator (fun _ => (1:ℝ)) | F n] ω)
    (hsmall : ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ n ≥ N, R ω n ≤ (n:ℝ)/4)
    (hno : ∀ᵐ ω ∂μ, ∀ A B C : ℝ, 0 < A → 0 < B → 0 < C →
      ∀ᶠ n : ℕ in atTop, r ω (2*n) ≤ A*n → L ω (2*n) ≤ B*Real.log n → C*H ω n < Real.log n)
    (hbasic : ∀ᵐ ω ∂μ, Monotone (R ω) ∧ (∀ n, 0 ≤ R ω n) ∧ Monotone (r ω) ∧ Monotone (L ω) ∧
      (∀ i, 0 ≤ f ω i) ∧ (∀ j, r ω j = 1 + ∑ i ∈ Finset.range j, f ω i) ∧
      (∀ n, 0 ≤ H ω n) ∧ (∀ n, R ω n ≤ (1+H ω n)*W ω n) ∧
      (∀ n, 0 ≤ V ω n) ∧ (∀ n, 0 ≤ W ω n) ∧ (∀ n, 0 ≤ D ω n))
    (hg : ∀ᵐ ω ∂μ, r ω =O[atTop] (fun n => (n:ℝ)+R ω n))
    (hls : ∀ᵐ ω ∂μ, (V ω+W ω+D ω) =O[atTop] (fun n => Real.log (Real.exp 1+r ω n))) :
    ∀ᵐ ω ∂μ, R ω =o[atTop] logSq := by

  choose c hc he using hloc
  have hlev := ae_all_iff.mpr (fun k => levy_excludes_entry μ F _ (hmeas.union (hG k).compl)
    (fun n => {ω | ω ∈ G k ∧ 1+V ω n+f ω n+D ω n ≤ c k*L ω n})
    (fun n => (he k n).mono fun _ h hh => h hh.1 hh.2))
  filter_upwards [hcov,hlev,hsmall,hno,hbasic,hg,hls] with ω hg hl hs hn hb he hlog
  obtain ⟨hm,hR,hr,hL,hf,hf',hH,hRW,hV,hW,hD⟩ := hb
  apply path_rate (R ω) (r ω) (L ω) (H ω) hm hR hs _ hr hn
  · intro h A ha
    obtain ⟨k,hk⟩ := hg
    have hlate := hl k (fun h0 => h0.elim h (fun hg => hg hk))
    apply late_bounds _ _ _ _ _ _ _ _ hr hL hf hf' hH hRW (c k) (hc k) _ hlog hV hW hD A ha
    filter_upwards [hlate] with n h' using (not_le.mp (fun hu => h' ⟨hk,hu⟩)).le
  · obtain ⟨K,hK,h⟩ := he.exists_pos
    refine ⟨K,hK,?_⟩
    filter_upwards [h.bound] with n h'
    rw [Real.norm_of_nonneg (add_nonneg (Nat.cast_nonneg n) (hR n))] at h'
    exact (le_abs_self _).trans h'

-- main.tex 261–282. Actual closed trajectory.
theorem rate_from_two_estimates
    {Ω : Type u} [mΩ : MeasurableSpace Ω]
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
      (Paper002.closedRun p q truth s_init (fun l=>r l ω) (fun l=>w l ω) j)≠0) :
    let run := fun n ω => closedRun p q truth s_init (fun j => r j ω) (fun j => w j ω) n
    let v := fun ω => closedTrajectory p q truth s_init (fun j => r j ω) (fun j => w j ω)
    let ε := fun ω => closedResidual p q truth s_init (fun j => r j ω) (fun j => w j ω)
    let F := fullReferenceFiltration r w hr hw
    let R := fun ω n => ∑ j ∈ Finset.range n, ε ω j ^ 2
    let a := fun ω => regressorEnergy (v ω)
    let V := fun ω n => energy (run n ω).1.2 ((run n ω).1.1-truth)
    let h := fun ω n => leverage (run n ω).1.2 (v ω n)
    let H := fun ω n => (Finset.range (n+1)).sup' (by simp) (fun i => if i < n then h ω i else 0)
    let M := fun ω => information s_init.1.2 (v ω)
    let L := fun ω n => Paper002.Moment.BurstWindow.smallestEigenvalue (by omega)
      (M ω n) (information_positive_all _ (v ω) hI n).isHermitian
    let D := fun ω n => Real.log (1+‖GramCov.euclideanOperator (M ω n)‖ / L ω n)

    let G := levels μ r w hr hw ν
    (∀ k, ∃ c : ℝ, 0 < c ∧ ∀ n, ∃ S : Set Ω, MeasurableSet S ∧
      (∀ᵐ ω ∂μ, ω ∈ S → ω ∈ G k → ∃ K, ∀ᶠ i in atTop, h ω i ≤ K) ∧
      (∀ᵐ ω ∂μ, ω ∈ G k →
        1+V ω n+coordinateSquare (v ω n)+D ω n ≤ c*L ω n →
        1/2 ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] ω)) →
    (∀ᵐ ω ∂μ, ∀ A B C : ℝ, 0 < A → 0 < B → 0 < C →
      ∀ᶠ n : ℕ in atTop, a ω (2*n) ≤ A*n → L ω (2*n) ≤ B*Real.log n → C*H ω n < Real.log n) →
    ∀ᵐ ω ∂μ, R ω =o[atTop] logSq := by
  intro run v ε F R a V h H M L D G hlocal hn
  have hG := levels_measurable μ r w hr hw ν
  have hcov := levels_cover μ r w hr hw ν hhigh href
  have hs := small_subsequence μ p q truth hPlantMin s_init hI r w hr hw σ ν hσ hν hmean hvar hhigh href hdefined
  have hd := ae_of_all μ fun ω => spectral_control (by omega) _ hI (v ω)
  let W := fun ω n => ∑ j ∈ Finset.range n, ε ω j ^ 2 / (1+h ω j)
  have hls := ls_rates μ p q truth hPlantMin s_init hI r w hr hw σ ν hσ hν hmean hvar hhigh href hdefined
  have hm := rate_measurable F (fun j ω => ε ω j) (closed_residual_adapted p q truth s_init r w hr hw)
  refine localized_rate μ F R a V W L H (fun ω n => coordinateSquare (v ω n)) D hm G hG hcov ?_ hs hn ?_
    (hls.mono fun _ x => x.1) ?_
  · intro k
    obtain ⟨c,hc,hl⟩ := hlocal k
    refine ⟨c,hc,?_⟩
    intro n
    obtain ⟨S,hS,hsafe,hprob⟩ := hl n
    have hm' := (show (⨆ n, F n) ≤ mΩ from iSup_le F.le) _ (hm.union (hG k).compl)
    have hb := condExp_mono (m := F n)
      ((integrable_const (μ := μ) (1:ℝ)).indicator hS) ((integrable_const (1:ℝ)).indicator hm')
      (by
        filter_upwards [hsafe,hls] with ω hu hls'
        by_cases hw' : ω ∈ S
        · have hok : ω ∈ {x | R x =o[atTop] logSq} ∪ (G k)ᶜ := by
            by_cases hg : ω ∈ G k
            · left
              obtain ⟨K,hK⟩ := hu hw' hg
              have hp (j : ℕ) : (run j ω).1.2.PosDef := closed_information_positive p q truth s_init hI _ _ j
              refine (Nonexit.bounded_leverage (a ω) (V ω) (ε ω) (h ω) ?_ ?_
                (fun j => leverage_nonnegative _ _ (hp j)) hls'.1 hls'.2 K hK).2
              · intro i
                exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              · intro j
                simpa [V,energy] using (hp j).posSemidef.2 ((run j ω).1.1-truth)
            · exact Or.inr hg
          rw [Set.indicator_of_mem hw',Set.indicator_of_mem hok]
        · rw [Set.indicator_of_notMem hw']
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    filter_upwards [hb,hprob] with ω hx hy using fun hg hu => (hy hg hu).trans hx
  · filter_upwards [hd] with ω hD
    have hp (j : ℕ) : (run j ω).1.2.PosDef := closed_information_positive p q truth s_init hI _ _ j
    have hh (j : ℕ) : 0 ≤ h ω j := leverage_nonnegative _ _ (hp j)
    have hu (n i : ℕ) (hi : i ≤ n) : (if i < n then h ω i else 0) ≤ H ω n :=
      Finset.le_sup' (fun j => if j < n then h ω j else 0) (Finset.mem_range.mpr (by omega : i < n+1))
    refine ⟨?_,fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _,regressor_energy_monotone _,
      hD.1,fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _,fun _ => rfl,?_,?_,?_,?_,hD.2.1⟩
    · exact fun i j hij => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hij) (fun _ _ _ => sq_nonneg _)
    · intro n
      simpa using hu n n le_rfl
    · intro n
      exact weighted_loss_to_loss (ε ω) (h ω) n (H ω n) (fun j _ => hh j)
        (fun j hj => by simpa [hj] using hu n j hj.le)
    · intro j
      simpa [V,energy] using (hp j).posSemidef.2 ((run j ω).1.1-truth)
    · exact fun n => Finset.sum_nonneg fun j _ =>
        div_nonneg (sq_nonneg _) (add_nonneg zero_le_one (hh j))
  · filter_upwards [hd,hls] with ω hD h' using h'.2.add hD.2.2

-- main.tex 137–143. Conditional assembly. Both outstanding estimates are explicit.
theorem performance_from_two_estimates (estimates :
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
    let a := fun ω => regressorEnergy (v ω)
    let V := fun ω n => energy (run n ω).1.2 ((run n ω).1.1-truth)
    let h := fun ω n => leverage (run n ω).1.2 (v ω n)
    let H := fun ω n => (Finset.range (n+1)).sup' (by simp) (fun i => if i < n then h ω i else 0)
    let M := fun ω => information s_init.1.2 (v ω)
    let L := fun ω n => Paper002.Moment.BurstWindow.smallestEigenvalue (by omega)
      (M ω n) (information_positive_all _ (v ω) hI n).isHermitian
    let D := fun ω n => Real.log (1+‖GramCov.euclideanOperator (M ω n)‖ / L ω n)

    let G := levels μ r w hr hw ν
    (∀ k, ∃ c : ℝ, 0 < c ∧ ∀ n, ∃ S : Set Ω, MeasurableSet S ∧
      (∀ᵐ ω ∂μ, ω ∈ S → ω ∈ G k → ∃ K, ∀ᶠ i in atTop, h ω i ≤ K) ∧
      (∀ᵐ ω ∂μ, ω ∈ G k →
        1+V ω n+coordinateSquare (v ω n)+D ω n ≤ c*L ω n →
        1/2 ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] ω)) ∧
    (∀ᵐ ω ∂μ, ∀ A B C : ℝ, 0 < A → 0 < B → 0 < C →
      ∀ᶠ n : ℕ in atTop, a ω (2*n) ≤ A*n → L ω (2*n) ≤ B*Real.log n → C*H ω n < Real.log n)) : Performance.{u} := by
  apply reduction
  intro Ω m μ inst p q truth hB s hI r w hr hw σ ν hσ hν hm hv hh href hd
  have h := estimates μ p q truth hB s hI r w hr hw σ ν hσ hν hm hv hh href hd
  exact rate_from_two_estimates μ p q truth hB s hI r w hr hw σ ν hσ hν hm hv hh href hd h.1 h.2
end TAC
