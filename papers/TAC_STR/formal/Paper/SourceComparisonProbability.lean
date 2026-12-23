import Paper.SourceComparisonCrossSeries

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace GramCov.RecordMeasure
open Real Matrix Polynomial Paper002 Paper002.Moment GramCov.SourceWeak GramCov.FrozenTracking
  GramCov.FrozenDerivative GramCov.LocalEnergy GramCov.ScoreComparison GramCov.GrowthState
  MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal ProbabilityTheory

/-- The two actual integrable series budgets provide a measurable remainder with explicit conditional probability convergence after division by L. -/
theorem comparison_remainder_conditional_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (J X L D : Ω→ℝ) (hJ : Integrable J μ) (hX : Integrable X μ)
    (hJn : 0≤ᵐ[μ]J) (hXn : 0≤ᵐ[μ]X)
    (hLm : Measurable[ℱ 0] L) (hL : ∀ω,1≤L ω) (hDL : ∀ω,D ω≤L ω)
    (CJ CX : ℝ) (hCJ : 0≤CJ) (hCX : 0≤CX)
    (hJce : μ[J|ℱ 0]≤ᵐ[μ]fun ω=>CJ*(D ω+1)/L ω)
    (hXce : μ[X|ℱ 0]≤ᵐ[μ]fun ω=>CX*(D ω+1)/L ω) :
    ∃R : Ω→ℝ,Measurable R ∧ R=ᵐ[μ](fun ω=>J ω+X ω) ∧ Integrable R μ ∧
    (0≤ᵐ[μ]R) ∧
    ∀ε : ℝ,0<ε→
      (μ[({ω|ε*L ω<R ω}).indicator (fun _=>(1:ℝ))|ℱ 0]≤ᵐ[μ]
        fun ω=>(CJ+CX)*(D ω+1)/(ε*(L ω)^2)) ∧
      ∀η : ℝ,0<η→∃Lstar : ℝ,1≤Lstar ∧
        ∀ᵐω∂μ,Lstar≤L ω→μ[({ω|ε*L ω<R ω}).indicator (fun _=>(1:ℝ))|ℱ 0] ω≤η := by
  let U:=fun ω=>J ω+X ω
  have hUi : Integrable U μ:=hJ.add hX
  let R:=hUi.aestronglyMeasurable.mk U
  have hRm : Measurable R:=hUi.aestronglyMeasurable.measurable_mk
  have heq : U=ᵐ[μ]R:=hUi.aestronglyMeasurable.ae_eq_mk
  have hRi : Integrable R μ:=hUi.congr heq
  have hRn : 0≤ᵐ[μ]R:=by filter_upwards [hJn,hXn,heq] with ω hj hx he;rw [←he];exact add_nonneg hj hx
  have hce : μ[R|ℱ 0]≤ᵐ[μ]fun ω=>(CJ+CX)*(D ω+1)/L ω:=by
    have hadd:=condExp_add hJ hX (ℱ 0)
    have he:=condExp_congr_ae (μ:=μ) (m:=ℱ 0) heq
    filter_upwards [hadd,he,hJce,hXce] with ω ha he hj hx
    change μ[U|ℱ 0] ω=μ[J|ℱ 0] ω+μ[X|ℱ 0] ω at ha
    rw [←he,ha]
    exact (add_le_add hj hx).trans_eq (by ring)
  refine ⟨R,hRm,heq.symm,hRi,hRn,?_⟩
  intro ε hε
  have hE : MeasurableSet {ω|ε*L ω<R ω}:=measurableSet_lt
    (measurable_const.mul (hLm.mono (ℱ.le 0) le_rfl)) hRm
  have hp:=conditional_random_threshold μ ℱ R L D (CJ+CX) ε hε hL hLm hRi hRn hce
    {ω|ε*L ω<R ω} hE (ae_of_all μ (fun ω ht=>ht.le))
  refine ⟨hp,?_⟩
  intro η hη
  let Lstar:=max 1 (2*(CJ+CX)/(ε*η))
  refine ⟨Lstar,le_max_left _ _,?_⟩
  filter_upwards [hp] with ω hω
  intro hentry
  have hLp : 0<L ω:=lt_of_lt_of_le zero_lt_one (hL ω)
  have hscale : 2*(CJ+CX)≤ε*η*L ω:=by
    have hh : 2*(CJ+CX)/(ε*η)≤L ω:=(le_max_right _ _).trans hentry
    have hh' := (div_le_iff₀ (mul_pos hε hη)).mp hh
    nlinarith only [hh']
  have hsize : D ω+1≤2*L ω:=by linarith [hDL ω,hL ω]
  apply hω.trans
  apply (div_le_iff₀ (mul_pos hε (sq_pos_of_pos hLp))).mpr
  have h1:=mul_le_mul_of_nonneg_left hsize (add_nonneg hCJ hCX)
  have h2:=mul_le_mul_of_nonneg_right hscale hLp.le
  nlinarith only [h1,h2]

end GramCov.RecordMeasure
