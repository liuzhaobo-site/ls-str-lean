import Paper.InitialHorizonNoise
import LegacyPaper002.SourceApplication
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Real Matrix MeasureTheory ProbabilityTheory Set Paper002 Paper002.Moment
open scoped BigOperators ENNReal ProbabilityTheory
namespace GramCov.FirCooling

theorem initial_horizon_noise_budget_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (w : ℕ→Ω→ℝ) (hw : ∀j,Measurable[F (j+1)] (w j))
    (T : Ω→ℕ) (hT : Measurable[F 0] T) :
    Measurable (fun ω=>∑j∈Finset.range (T ω),ENNReal.ofReal ((w j ω)^2)) := by
  have hm : Measurable (fun z : ℕ×Ω=>∑j∈Finset.range z.1,ENNReal.ofReal ((w j z.2)^2)):=
    measurable_from_prod_countable_right (fun n=>Finset.measurable_fun_sum (Finset.range n)
      (fun j hj=>(((hw j).mono (F.le (j+1)) le_rfl).pow_const 2).ennreal_ofReal))
  exact hm.comp ((hT.mono (F.le 0) le_rfl).prodMk measurable_id)

theorem initial_horizon_total_energy_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (V0 : Ω→ℝ) (hV0 : Measurable[F 0] V0) (hVn : ∀ω,0≤V0 ω)
    (w : ℕ→Ω→ℝ) (hw : ∀j,Measurable[F (j+1)] (w j)) (κ : ℝ) (hκ : 0<κ)
    (hvar : ∀j,μ[(fun ω=>(w j ω)^2)|F j]=ᵐ[μ]fun _=>κ)
    (T : Ω→ℕ) (hT : Measurable[F 0] T) :
    positiveConditionalMoment (F 0) μ
      (fun ω=>ENNReal.ofReal (V0 ω)+∑j∈Finset.range (T ω),ENNReal.ofReal ((w j ω)^2))≤ᵐ[μ]
      fun ω=>ENNReal.ofReal (V0 ω+κ*(T ω:ℝ)) := by
  have hn:=initial_horizon_noise_square_moment μ F w hw κ hκ hvar T hT
  have hadd:=positive_moment_add (F 0) μ (F.le 0) _ _ (hV0.mono (F.le 0) le_rfl).ennreal_ofReal
    (initial_horizon_noise_budget_measurable F w hw T hT)
  have hknown:=Paper002.Moment.SourceApplication.positive_moment_known (F 0) μ (F.le 0) _ hV0.ennreal_ofReal
  filter_upwards [hn,hadd,hknown] with ω hn ha hk
  rw [ha,hk]
  apply (add_le_add_left hn _).trans_eq
  exact (ENNReal.ofReal_add (hVn ω) (by positivity)).symm
end GramCov.FirCooling
