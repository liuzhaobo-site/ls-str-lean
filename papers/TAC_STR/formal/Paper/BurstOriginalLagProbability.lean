import Paper.BurstLocalizedProbability
import Paper.BurstMomentOrder
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory ENNReal BigOperators Topology
namespace Paper002.Moment.BurstWindow
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- latex/main.tex:160-165,1004-1011. Original random conditional ν-moment envelope, with no deterministic envelope assumption.
-- R_m is a deterministic localization constant; the conditional probability always concerns the corresponding deterministic-R_m event.
theorem original_future_noise_lag_probability (d : ℕ) (hd : 0<d) (σ ν ε η : ℝ)
    (hσ : 0<σ^2) (hν : 2<ν) (hε : 0<ε) (hη : 0<η)
    (F : Filtration ℕ mΩ) (w : ℕ → Ω → ℝ)
    (hw : ∀ n,Measurable[F (n+1)] (w n))
    (hvar : ∀ n,μ[(fun ω=>w n ω^2)|F n]=ᵐ[μ]fun _=>σ^2)
    (hmean : ∀ n,μ[w n|F n]=ᵐ[μ]fun _=>0)
    (hhigh : ∀ᵐ ω ∂μ,∃ K : ℝ,0≤K ∧ ∀ n,
      positiveConditionalMoment (F n) μ (fun x=>ENNReal.ofReal (|w n x|^ν)) ω≤ENNReal.ofReal K) :
    ∃ s : ℝ,2<s ∧ s<ν ∧ s<3 ∧ ∀ᵐ ω ∂μ,
      ∃ m : ℕ,∃ R : ℝ,0<R ∧ ω∈momentLocalization μ F w s m ∧
        (∀ N,MeasurableSet (futureNoiseLagGood w N d (σ^2) ε R)) ∧
        ∀ᶠ N in atTop,1-2*η≤
          (μ[(futureNoiseLagGood w N d (σ^2) ε R).indicator (fun _=>(1:ℝ))|F N]) ω := by
  obtain ⟨s,hs,hsν,hs3⟩:=admissible_moment_order ν hν
  have hs4 : s≤4 := by linarith
  have hhighs:=lower_conditional_moment_envelope F w hw s ν (by linarith) hsν.le hhigh
  have hcover:=moment_localization_cover μ F w s hhighs
  choose R hR hprob using fun m : ℕ=>localized_future_noise_lag_probability (μ:=μ) d hd σ s ε η m hσ hs hs4 hε hη
  have hb : ∀ᵐ ω ∂μ,∀ m N : ℕ,
      1-η-(μ[(momentLocalization μ F w s m)ᶜ.indicator (fun _=>(1:ℝ))|F N]) ω≤
        (μ[(futureNoiseLagGood w N d (σ^2) ε (R m)).indicator (fun _=>(1:ℝ))|F N]) ω := by
    apply ae_all_iff.mpr
    intro m
    apply ae_all_iff.mpr
    intro N
    exact (hprob m F w hw hvar hmean N).2
  have hl : ∀ᵐ ω ∂μ,∀ m : ℕ,Tendsto
      (fun N=>(μ[(momentLocalization μ F w s m)ᶜ.indicator (fun _=>(1:ℝ))|F N]) ω)
      atTop (𝓝 ((momentLocalization μ F w s m)ᶜ.indicator (fun _=>(1:ℝ)) ω)) := by
    apply ae_all_iff.mpr
    intro m
    exact conditional_indicator_limit μ F (momentLocalization μ F w s m)ᶜ
      (moment_localization_measurable μ F w s m).compl
  refine ⟨s,hs,hsν,hs3,?_⟩
  filter_upwards [hcover,hb,hl] with ω hcover hb hl
  obtain ⟨m,hm⟩:=hcover
  refine ⟨m,R m,hR m,hm,fun N=>(hprob m F w hw hvar hmean N).1,?_⟩
  have hzero : Tendsto
      (fun N=>(μ[(momentLocalization μ F w s m)ᶜ.indicator (fun _=>(1:ℝ))|F N]) ω)
      atTop (𝓝 0) := by simpa [hm] using hl m
  have he : ∀ᶠ N in atTop,(μ[(momentLocalization μ F w s m)ᶜ.indicator (fun _=>(1:ℝ))|F N]) ω<η :=
    (tendsto_order.mp hzero).2 η hη
  filter_upwards [he] with N hN
  have hbound:=hb m N
  linarith

end Paper002.Moment.BurstWindow
