import Paper.SourceEntryCross

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
  MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal ProbabilityTheory Classical

/-- Dummy scales outside the original F0 entry event remove every all-space entry-smallness premise, while agreeing exactly on that event. -/
theorem source_comparison_entry_scales {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (Entry : Set Ω) (hEntry : MeasurableSet[ℱ 0] Entry)
    (L H D : Ω→ℝ) (hLm : Measurable[ℱ 0] L) (hHm : Measurable[ℱ 0] H) (hDm : Measurable[ℱ 0] D)
    (hL : ∀ω∈Entry,1≤L ω) (hH : ∀ω∈Entry,L ω≤H ω)
    (hD : ∀ω∈Entry,0≤D ω) (hDL : ∀ω∈Entry,D ω≤L ω) :
    let Lc:=Entry.piecewise L (fun _=>1)
    let Hc:=Entry.piecewise H (fun _=>1)
    let Dc:=Entry.piecewise D (fun _=>0)
    Measurable[ℱ 0] Lc ∧ Measurable[ℱ 0] Hc ∧ Measurable[ℱ 0] Dc ∧
      (∀ω,1≤Lc ω) ∧ (∀ω,Lc ω≤Hc ω) ∧ (∀ω,0≤Dc ω) ∧ (∀ω,Dc ω≤Lc ω) ∧
      ∀ω∈Entry,Lc ω=L ω ∧ Hc ω=H ω ∧ Dc ω=D ω := by
  dsimp only
  refine ⟨hLm.piecewise hEntry measurable_const,hHm.piecewise hEntry measurable_const,
    hDm.piecewise hEntry measurable_const,?_,?_,?_,?_,?_⟩
  · intro ω
    by_cases he : ω∈Entry
    · simpa only [Set.piecewise_eq_of_mem Entry L (fun _=>1) he] using hL ω he
    · simp only [Set.piecewise_eq_of_notMem Entry L (fun _=>1) he,le_refl]
  · intro ω
    by_cases he : ω∈Entry
    · simpa only [Set.piecewise_eq_of_mem Entry L (fun _=>1) he,Set.piecewise_eq_of_mem Entry H (fun _=>1) he] using hH ω he
    · simp only [Set.piecewise_eq_of_notMem Entry L (fun _=>1) he,Set.piecewise_eq_of_notMem Entry H (fun _=>1) he,le_refl]
  · intro ω
    by_cases he : ω∈Entry
    · simpa only [Set.piecewise_eq_of_mem Entry D (fun _=>0) he] using hD ω he
    · simp only [Set.piecewise_eq_of_notMem Entry D (fun _=>0) he,le_refl]
  · intro ω
    by_cases he : ω∈Entry
    · simpa only [Set.piecewise_eq_of_mem Entry D (fun _=>0) he,Set.piecewise_eq_of_mem Entry L (fun _=>1) he] using hDL ω he
    · simp only [Set.piecewise_eq_of_notMem Entry D (fun _=>0) he,Set.piecewise_eq_of_notMem Entry L (fun _=>1) he,zero_le_one]
  · intro ω he
    exact ⟨Set.piecewise_eq_of_mem Entry L (fun _=>1) he,Set.piecewise_eq_of_mem Entry H (fun _=>1) he,
      Set.piecewise_eq_of_mem Entry D (fun _=>0) he⟩

/-- The actual entry-localized integrable series produce a genuine oProb(L) remainder on the original entry event, without assuming D<=L off that event. -/
theorem comparison_remainder_on_entry_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (Entry : Set Ω) (hEntry : MeasurableSet[ℱ 0] Entry)
    (J X L D Lc Dc : Ω→ℝ) (hJ : Integrable J μ) (hX : Integrable X μ)
    (hJn : 0≤ᵐ[μ]J) (hXn : 0≤ᵐ[μ]X)
    (hLm : Measurable[ℱ 0] L) (hLcm : Measurable[ℱ 0] Lc)
    (hLc : ∀ω,1≤Lc ω) (hDc : ∀ω,Dc ω≤Lc ω)
    (heq : ∀ω∈Entry,Lc ω=L ω ∧ Dc ω=D ω)
    (CJ CX : ℝ) (hCJ : 0≤CJ) (hCX : 0≤CX)
    (hJce : μ[J|ℱ 0]≤ᵐ[μ]fun ω=>CJ*(Dc ω+1)/Lc ω)
    (hXce : μ[X|ℱ 0]≤ᵐ[μ]fun ω=>CX*(Dc ω+1)/Lc ω) :
    ∃R : Ω→ℝ,Measurable R ∧ R=ᵐ[μ](fun ω=>J ω+X ω) ∧ Integrable R μ ∧ (0≤ᵐ[μ]R) ∧
      ∀ε : ℝ,0<ε→
        (∀ᵐω∂μ,ω∈Entry→μ[({ω|ω∈Entry ∧ ε*L ω<R ω}).indicator (fun _=>(1:ℝ))|ℱ 0] ω≤
          (CJ+CX)*(D ω+1)/(ε*(L ω)^2)) ∧
        ∀η : ℝ,0<η→∃Lstar : ℝ,1≤Lstar ∧
          ∀ᵐω∂μ,ω∈Entry→Lstar≤L ω→
            μ[({ω|ω∈Entry ∧ ε*L ω<R ω}).indicator (fun _=>(1:ℝ))|ℱ 0] ω≤η := by
  obtain ⟨R,hRm,hReq,hRi,hRn,hprob⟩:=comparison_remainder_conditional_probability μ ℱ J X Lc Dc hJ hX hJn hXn
    hLcm hLc hDc CJ CX hCJ hCX hJce hXce
  refine ⟨R,hRm,hReq,hRi,hRn,?_⟩
  intro ε hε
  have hbad : MeasurableSet {ω|ω∈Entry ∧ ε*L ω<R ω}:=
    ((ℱ.le 0) _ hEntry).inter (measurableSet_lt (measurable_const.mul (hLm.mono (ℱ.le 0) le_rfl)) hRm)
  have hbadc : MeasurableSet {ω|ε*Lc ω<R ω}:=
    measurableSet_lt (measurable_const.mul (hLcm.mono (ℱ.le 0) le_rfl)) hRm
  have hsub : {ω|ω∈Entry ∧ ε*L ω<R ω}⊆{ω|ε*Lc ω<R ω}:=by
    intro ω hω
    change ε*Lc ω<R ω
    rw [(heq ω hω.1).1]
    exact hω.2
  have hind : ({ω|ω∈Entry ∧ ε*L ω<R ω}).indicator (fun _=>(1:ℝ))≤
      ({ω|ε*Lc ω<R ω}).indicator (fun _=>(1:ℝ)):=by
    intro ω
    by_cases he : ω∈{ω|ω∈Entry ∧ ε*L ω<R ω}
    · rw [Set.indicator_of_mem he,Set.indicator_of_mem (hsub he)]
    · rw [Set.indicator_of_notMem he]
      exact Set.indicator_nonneg (fun _ _=>zero_le_one) ω
  have hmono:=condExp_mono (m:=ℱ 0) ((integrable_const (μ:=μ) (1:ℝ)).indicator hbad)
    ((integrable_const (μ:=μ) (1:ℝ)).indicator hbadc) (ae_of_all μ hind)
  have hp:=hprob ε hε
  refine ⟨?_,?_⟩
  · filter_upwards [hmono,hp.1] with ω hm hb
    intro he
    exact hm.trans (by simpa only [(heq ω he).1,(heq ω he).2] using hb)
  · intro η hη
    obtain ⟨Lstar,hstar,hst⟩:=hp.2 η hη
    refine ⟨Lstar,hstar,?_⟩
    filter_upwards [hmono,hst] with ω hm hb
    intro he hL
    exact hm.trans (hb (by simpa only [(heq ω he).1] using hL))

end GramCov.RecordMeasure
