import TAC.LeverageFinal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
namespace TAC
open MeasureTheory Filter Paper002 Paper002.Moment.BurstWindow GramCov.FirCooling
open scoped ProbabilityTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
-- main.tex 196–206, 261–272. The level G may depend on the entire future.
-- Only the strata are required to be known at restart.
theorem restart_union (F : Filtration ℕ m) (n : ℕ) (G : Set Ω) (I : Ω → Prop)
    (R : Ω → Prop) (C : ℕ → Set Ω) (hm : ∀ j, MeasurableSet[F n] (C j))
    (hc : ∀ ω, I ω → ∃ j, ω ∈ C j)
    (hs : ∀ j, ∃ E : Set Ω, MeasurableSet E ∧
      (∀ᵐ ω ∂μ, ω ∈ E → ω ∈ C j → ω ∈ G → R ω) ∧
      (∀ᵐ ω ∂μ, ω ∈ G → I ω → ω ∈ C j →
        1/2 ≤ μ[E.indicator (fun _ => (1:ℝ)) | F n] ω)) :
    ∃ S : Set Ω, MeasurableSet S ∧ (∀ᵐ ω ∂μ, ω ∈ S → ω ∈ G → R ω) ∧
      (∀ᵐ ω ∂μ, ω ∈ G → I ω → 1/2 ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] ω) := by
  choose E he hr hp using hs
  let S := ⋃ j, C j ∩ E j
  have hS : MeasurableSet S := MeasurableSet.iUnion fun j => (F.le n _ (hm j)).inter (he j)
  refine ⟨S,hS,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr hr] with ω h
    intro hw
    obtain ⟨j,hj,hj'⟩ := Set.mem_iUnion.mp hw
    exact h j hj' hj
  have hu (j : ℕ) : ∀ᵐ ω ∂μ, ω ∈ C j →
      μ[(E j).indicator (fun _ => (1:ℝ)) | F n] ω ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] ω := by
    have hi := (integrable_const (μ := μ) (1:ℝ)).indicator (he j)
    have h := condExp_mono (m := F n) (hi.indicator (F.le n _ (hm j)))
      ((integrable_const (1:ℝ)).indicator hS) (by
        filter_upwards with ω
        by_cases hw : ω ∈ C j ∩ E j
        · have hw' : ω ∈ S := Set.mem_iUnion.mpr ⟨j,hw⟩
          simp [hw.1,hw.2,hw']
        · rw [Set.indicator_indicator,Set.indicator_of_notMem hw]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    filter_upwards [h,condExp_indicator hi (hm j)] with ω h1 h2
    intro hw
    rw [h2,Set.indicator_of_mem hw] at h1
    exact h1
  filter_upwards [ae_all_iff.mpr hu,ae_all_iff.mpr hp] with ω h h'
  intro hg hi
  obtain ⟨j,hj⟩ := hc ω hi
  exact (h' j hg hi hj).trans (h j hj)

-- main.tex 195–206 and 261–282. Local estimates may use deterministic
-- lower and upper bounds j and j+1 for the random initial eigenvalue.
universe u
theorem performance_from_strata (estimates :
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
    (∀ k, ∃ c : ℝ, 0 < c ∧ ∀ n, ∀ j : ℕ, ∃ S : Set Ω, MeasurableSet S ∧
      (∀ᵐ ω ∂μ, ω ∈ S → (j:ℝ) ≤ L ω n → L ω n < (j:ℝ)+1 → ω ∈ G k → ∃ K, ∀ᶠ i in atTop, h ω i ≤ K) ∧
      (∀ᵐ ω ∂μ, ω ∈ G k →
        1+V ω n+coordinateSquare (v ω n)+D ω n ≤ c*L ω n →
        (j:ℝ) ≤ L ω n → L ω n < (j:ℝ)+1 → 1/2 ≤ μ[S.indicator (fun _ => (1:ℝ)) | F n] ω))) : Performance.{u} := by
  apply performance_from_entry
  intro Ω m μ inst p q truth hB s hI r w hr hw σ ν hσ hν hm hv hh href hd run v F V h M L D G k
  obtain ⟨c,hc,he⟩ := estimates μ p q truth hB s hI r w hr hw σ ν hσ hν hm hv hh href hd k
  refine ⟨c,hc,fun n => ?_⟩
  have hM : Measurable[F n] (fun ω => M ω n) := by
    simp only [M,v,← closed_information]
    exact (closed_run_adapted p q truth s r w hr hw n).fst.snd
  have hL : Measurable[F n] (fun ω => L ω n) :=
    smallest_eigenvalue_measurable (mΩ := F n) (by omega) _ hM
      (fun ω => (information_positive_all _ (v ω) hI n).isHermitian)
  let C := fun j : ℕ => {ω | (j:ℝ) ≤ L ω n ∧ L ω n < (j:ℝ)+1}
  refine restart_union μ F n (G k) _ _ C (fun j =>
    (measurableSet_le measurable_const hL).inter (measurableSet_lt hL measurable_const)) ?_ ?_
  · intro ω _
    have hp : 0 < L ω n := smallest_eigenvalue_positive (by omega) _ _
      (information_positive_all _ (v ω) hI n)
    exact ⟨⌊L ω n⌋₊,Nat.floor_le hp.le,Nat.lt_floor_add_one _⟩
  · intro j
    obtain ⟨S,hs,hsafe,hprob⟩ := he n j
    exact ⟨S,hs,hsafe.mono fun _ h1 h2 h3 => h1 h2 h3.1 h3.2,
      hprob.mono fun _ h1 h2 h3 h4 => h1 h2 h3 h4.1 h4.2⟩
end TAC
